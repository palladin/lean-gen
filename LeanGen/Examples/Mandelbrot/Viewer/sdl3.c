/* Lean FFI for a single SDL3 window. All calls run on the video thread. */
#include <lean/lean.h>
#include <SDL3/SDL.h>

static SDL_Window *window;
static SDL_Renderer *renderer;
static SDL_Texture *texture;

static lean_obj_res failure(const char *message) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

static void release(void) {
  if (texture) SDL_DestroyTexture(texture);
  if (renderer) SDL_DestroyRenderer(renderer);
  if (window) SDL_DestroyWindow(window);
  texture = NULL;
  renderer = NULL;
  window = NULL;
  SDL_Quit();
}

lean_obj_res lean_gen_sdl_open(b_lean_obj_arg title, uint32_t w, uint32_t h) {
  if (window) return failure("The Mandelbrot window is already open");
  if (!SDL_Init(SDL_INIT_VIDEO) ||
      !SDL_CreateWindowAndRenderer(lean_string_cstr(title), 2*w, 2*h,
                                   SDL_WINDOW_RESIZABLE, &window, &renderer) ||
      !SDL_SetRenderLogicalPresentation(renderer, w, h, SDL_LOGICAL_PRESENTATION_LETTERBOX))
    goto error;
  texture = SDL_CreateTexture(renderer, SDL_PIXELFORMAT_XRGB8888, SDL_TEXTUREACCESS_STREAMING, w, h);
  if (!texture || !SDL_SetTextureScaleMode(texture, SDL_SCALEMODE_LINEAR)) goto error;
  return lean_io_result_mk_ok(lean_box(0));
error: {
    lean_obj_res err = failure(SDL_GetError());
    release();
    return err;
  }
}

lean_obj_res lean_gen_sdl_close(void) {
  release();
  return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res lean_gen_sdl_quit_requested(void) {
  SDL_Event e;
  while (SDL_PollEvent(&e)) {
    if (e.type == SDL_EVENT_QUIT || e.type == SDL_EVENT_WINDOW_CLOSE_REQUESTED ||
        (e.type == SDL_EVENT_KEY_DOWN && (e.key.key == SDLK_Q || e.key.key == SDLK_ESCAPE)))
      return lean_io_result_mk_ok(lean_box(1));
  }
  return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res lean_gen_sdl_title(b_lean_obj_arg title) {
  if (!SDL_SetWindowTitle(window, lean_string_cstr(title))) return failure(SDL_GetError());
  return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res lean_gen_sdl_present(b_lean_obj_arg frame) {
  if (!texture) return failure("The Mandelbrot window is closed");
  const size_t row = (size_t)texture->w * sizeof(uint32_t);
  if (lean_sarray_size(frame) != row * texture->h) return failure("Invalid Mandelbrot frame size");
  void *dest;
  int pitch;
  if (!SDL_LockTexture(texture, NULL, &dest, &pitch)) return failure(SDL_GetError());
  /* The texture may pad each row. Lean's framebuffer is tightly packed. */
  for (int y = 0; y < texture->h; ++y)
    SDL_memcpy((uint8_t *)dest + (size_t)y * pitch, lean_sarray_cptr(frame) + y * row, row);
  SDL_UnlockTexture(texture);
  if (!SDL_RenderClear(renderer) || !SDL_RenderTexture(renderer, texture, NULL, NULL) ||
      !SDL_RenderPresent(renderer)) return failure(SDL_GetError());
  return lean_io_result_mk_ok(lean_box(0));
}
