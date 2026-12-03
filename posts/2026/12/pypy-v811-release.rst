.. title: PyPy v8.1.1 release
.. slug: pypy-v811-release
.. date: 2026-12-03 08:00:00 UTC
.. tags: release
.. category: 
.. link: 
.. description: 
.. type: rst
.. author: mattip

===============================================================
PyPy v8.1.1: release of python 2.7 and 3.12 released 2026-12-03
===============================================================

The PyPy team is proud to release version 8.1.1 of PyPy after the previous
release on Oct 14, 2026. We have dropped 3.11. Increased compatibility with
CPython's C API changed some of the structs exposed in the C headers, so we are
bumping the version to 8.1. We have seen a lot of activity: people
have been using various tools to fuzz and analyse the interpreter and this has
led to a lot of churn for edge case compatibility and crash protection. We have
also started passing many more tests on all platforms, and have removed the last
vestiges of RPython unicode from the interpreter, allowing us to simplify
RPython. This becomes important as the long-term effort to make RPython
compatible with python3 (rpython3_ )has move forward.

The release includes two different interpreters:

- PyPy2.7, supporting the syntax and the features of
  Python 2.7 including the stdlib for CPython 2.7.18+ (the ``+`` is for
  backported security updates)

- PyPy3.12, supporting the syntax and features of Python 3.12, including the
  stdlib for CPython 3.12.16.

The interpreters are based on much the same codebase, thus the double
release.

We recommend updating. You can find links to download the releases here:

    https://pypy.org/download.html

We would like to thank our donors for the continued support of the PyPy
project. If PyPy is not quite good enough for your needs, we are available for
`direct consulting`_ work. If PyPy is helping you out, we would love to hear
about it and encourage submissions to our blog_ via a pull request
to https://github.com/pypy/pypy.org

We would also like to thank our contributors and encourage new people to join
the project. PyPy has many layers and we need help with all of them: bug fixes,
`PyPy`_ and `RPython`_ documentation improvements, or general `help`_ with
making RPython's JIT even better.

If you are a python library maintainer and use C-extensions, please consider
making a CFFI_ version of your library that would be performant
on PyPy. Failing that, PyPy will soon support the cp312-abi3 tag for limited
ABI wheels.  In any case, `cibuildwheel`_ supports building wheels for PyPy.

.. _`PyPy`: https://doc.pypy.org/
.. _`RPython`: https://rpython.readthedocs.org
.. _`help`: https://doc.pypy.org/project-ideas.html
.. _CFFI: https://cffi.readthedocs.io
.. _`cibuildwheel`: https://github.com/joerick/cibuildwheel
.. _blog: https://pypy.org/blog
.. _HPy: https://hpyproject.org/
.. _direct consulting: https://www.pypy.org/pypy-sponsors.html
.. _rpython3: https://github.com/pypy/pypy/issues/5601

What is PyPy?
=============

PyPy is a Python interpreter, a drop-in replacement for CPython.
It's fast (`PyPy and CPython`_ performance
comparison) due to its integrated tracing JIT compiler.

We also welcome developers of other `dynamic languages`_ to see what RPython
can do for them.

We provide binary builds for:

* **x86** machines on most common operating systems
  (Linux 32/64 bits, Mac OS 64 bits, Windows 64 bits)

* 64-bit **ARM** machines running Linux (``aarch64``) and macos (``macos_arm64``).

PyPy supports Windows 32-bit, Linux PPC64 big- and little-endian, Linux ARM
32 bit, RISC-V RV64IMAFD Linux, and s390x Linux but does not release binaries.
Please reach out to us if you wish to sponsor binary releases for those
platforms. Downstream packagers provide binary builds for debian, Fedora,
conda, OpenBSD, FreeBSD, Gentoo, and more.

.. _`PyPy and CPython`: https://speed.pypy.org
.. _`dynamic languages`: https://rpython.readthedocs.io/en/latest/examples.html




What else is new?
=================

For more information about the release, see the `full changelog`_.

Please update, and continue to help us make PyPy better.

Cheers,
The PyPy Team

.. _`full changelog`: https://doc.pypy.org/en/latest/release-v8.1.1.html#changelog 
