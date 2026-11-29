"""registry.py - stand-in for the registry of the bot's checker, so that the copied files in bot/ and checker/ run here.

The bot's registry lists every program the bot may run and checks each binary against a build record. Here only
two programs are looked up, dnascan and detour, which `python3 tools/dna/dna.py build` compiles into tools/dna/bin/
(env DNA_BIN names another folder). This file is not a copy of the bot's.
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
DNA = os.path.dirname(HERE)                 # tools/dna
EXE = ".exe" if os.name == "nt" else ""
MAX_N = 16
MAX_N_EXACT = 14


def bin_dir():
    return os.environ.get("DNA_BIN") or os.path.join(DNA, "bin")


def binary(program):
    exe = os.path.join(bin_dir(), program + EXE)
    if not os.path.exists(exe):
        raise RuntimeError("%s is not built: run  python3 tools/dna/dna.py build" % exe)
    return exe
