"""normalise.py - the one difference between two runs of the DNA of a word: its two timings.

normalise(data) replaces the values of "scan_cpu_s" (CPU seconds of the scan) and "wall_s" (wall-clock seconds of the
job) in the bytes of a .dna.json by 0 and changes nothing else. Used by make_reference.py and by ../test.py.
"""
import re

_TIMES = re.compile(rb'"(scan_cpu_s|wall_s)":[^,}]*')


def normalise(data):
    return _TIMES.sub(lambda m: b'"' + m.group(1) + b'":0', data)
