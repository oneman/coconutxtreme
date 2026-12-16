# Native builds of the C ports (the games themselves are the .html files).
#   make badaboom            X11 window (libxcb) + GMP + PipeWire, fixed point only
#   make badaboom_directraw  no display server: DRM/KMS screen + hidraw input + PipeWire (run from a text console)
#   make solarsystem         X11 window (libxcb) + GMP + PipeWire (sound when you get out and walk)
CC ?= cc
CFLAGS ?= -O2

all: badaboom badaboom_directraw

badaboom: badaboom.c
	$(CC) $(CFLAGS) -o $@ $< $$(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3) -lgmp -lpthread

badaboom_directraw: badaboom_directraw.c
	$(CC) $(CFLAGS) -o $@ $< $$(pkg-config --cflags --libs libpipewire-0.3) -lm -lpthread

solarsystem: solarsystem.c
	$(CC) $(CFLAGS) -o $@ $< $$(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3) -lgmp -lm -lpthread

clean:
	rm -f badaboom badaboom_directraw solarsystem

.PHONY: all clean
