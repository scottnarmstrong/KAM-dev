/* fewmaps.c : let many Lean processes share a node whose limit on open files is low.

   Lean maps every library file it imports and keeps the mapping, so one process that checks a
   block holds about 6,000 open files. With fs.file-max = 131072 only 22 such processes fit on a
   node. When a mapping is refused, Lean reads the file into ordinary memory instead (the
   fallback in lean_compacted_region_read, src/library/module.cpp). This library refuses the
   private, non-executable mappings of files smaller than FEWMAPS_BYTES. It changes no data:
   Lean reads the same files through its own code.

     gcc -O2 -shared -fPIC -o fewmaps.so fewmaps.c -ldl
     FEWMAPS_BYTES=400000 LD_PRELOAD=$PWD/fewmaps.so lean ...                                  */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <stdlib.h>
#include <sys/mman.h>

typedef void *(*map)(void *, size_t, int, int, int, off_t);

void *mmap(void *at, size_t size, int prot, int flags, int fd, off_t from) {
    static map real;
    static size_t limit;
    if (!real) {
        const char *s = getenv("FEWMAPS_BYTES");
        limit = s ? strtoull(s, 0, 10) : 0;
        real = (map)dlsym(RTLD_NEXT, "mmap");
    }
    if (at && fd >= 0 && size < limit && (flags & MAP_PRIVATE) && !(prot & PROT_EXEC)) {
        errno = ENOMEM;
        return MAP_FAILED;
    }
    return real(at, size, prot, flags, fd, from);
}

void *mmap64(void *at, size_t size, int prot, int flags, int fd, off_t from) {
    return mmap(at, size, prot, flags, fd, from);
}
