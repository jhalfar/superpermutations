"""limits.py - stand-in for the bot's limits module: start a child process at the lowest priority.

The bot also sets a memory limit and cleans the environment of the child. Here the child is dnascan or detour, built
from the sources in this folder, and runs with the environment of the caller. This file is not a copy of the bot's.
"""
import os
import subprocess


def popen(cmd, mem_gb=None, rlimit="as", **kw):
    if os.name == "nt":
        kw["creationflags"] = kw.get("creationflags", 0) | 0x40         # IDLE_PRIORITY_CLASS
        return subprocess.Popen(cmd, **kw)

    def pre():
        os.nice(19)
    return subprocess.Popen(cmd, preexec_fn=pre, **kw)
