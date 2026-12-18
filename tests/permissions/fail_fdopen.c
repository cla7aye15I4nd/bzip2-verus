// Linux fault injection for the two output-open helpers.
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

static int last_fd = -1;

static void check_closed(void) {
    if (last_fd >= 0 && (fcntl(last_fd, F_GETFD) != -1 || errno != EBADF))
        _exit(91);
}

FILE *fdopen(int fd, const char *mode) {
    (void)mode;
    last_fd = fd;
    errno = ENOMEM;
    return NULL;
}

__attribute__((destructor)) static void on_exit_check(void) {
    if (last_fd < 0)
        _exit(92);
    check_closed();
}
