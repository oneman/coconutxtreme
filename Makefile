# Native builds of the C ports (the games themselves are the .html files).
#   make badaboom            X11 window (libxcb) + GMP + PipeWire, fixed point only
#   make badaboom_directraw  no display server: DRM/KMS screen + hidraw input + PipeWire (run from a text console)
#   make badaboom_rtx        badaboom with the RAYTRACE mode traced on an RTX GPU (Vulkan ray queries), see badaboom_rtx.c
#   make badaboom_rtx_spv    regenerate badaboom_rtx_spv.h from badaboom_rtx.comp (needs glslangValidator)
#   make solarsystem        X11 window (libxcb) + GMP + PipeWire (sound when you get out and walk)
CC ?= cc
CFLAGS ?= -O2

all: badaboom badaboom_directraw

badaboom: badaboom.c
	$(CC) $(CFLAGS) -o $@ $< $$(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3) -lgmp -lpthread

badaboom_directraw: badaboom_directraw.c
	$(CC) $(CFLAGS) -o $@ $< $$(pkg-config --cflags --libs libpipewire-0.3) -lm -lpthread

badaboom_rtx: badaboom_rtx.c badaboom.c badaboom_rtx_spv.h
	$(CC) $(CFLAGS) -o $@ $< $$(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3 vulkan) -lgmp -lpthread

GLSL = glslangValidator --target-env vulkan1.2 -S comp -o /dev/stdout
badaboom_rtx_spv: badaboom_rtx.comp
	{ echo '/* generated from badaboom_rtx.comp by make badaboom_rtx_spv: do not edit */'; \
	  $(GLSL) --vn RTX_TRACE_SPV badaboom_rtx.comp; $(GLSL) -DUNPACK --vn RTX_UNPACK_SPV badaboom_rtx.comp; } | grep -v '^badaboom_rtx.comp$$' > badaboom_rtx_spv.h

solarsystem: solarsystem.c
	$(CC) $(CFLAGS) -o $@ $< $$(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3) -lgmp -lm -lpthread

clean:
	rm -f badaboom badaboom_directraw badaboom_rtx solarsystem

.PHONY: all clean badaboom_rtx_spv
