"""Computer part 1 (Proposition 4.3): compiles path_identity.cpp and checks its output.

Columns of the program: N, graphs, graphs with a nonzero defect, 1 if every pattern was separable, graphs on which the identity fails
if opposite directions are ignored in the rule U, graphs on which it fails if opposite orders are ignored, graphs that contain a
subgraph Q, graphs on which the identity without the cube term fails.
The first line belongs to the example in the text, which can be done by hand: R, the right side, and the right side with the two wrong rules.
"""
import os
import shutil
import subprocess
import sys
import tempfile

GRAPHS = [628, 7010, 32370, 77093, 103439, 79791, 33390, 5944]
NO_DIRECTION = [85, 2410, 17459, 50748, 74748, 60590, 26099, 4729]
NO_ORDER = [17, 847, 10641, 38028, 60923, 51553, 22810, 4216]


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    compiler = os.environ.get("CXX") or shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if compiler is None:
        sys.exit("no C++ compiler found; set the variable CXX")
    with tempfile.TemporaryDirectory() as folder:
        program = os.path.join(folder, "path_identity")
        subprocess.run([compiler, "-O2", "-std=c++17", "-o", program, os.path.join(here, "path_identity.cpp")], check=True)
        text = subprocess.run([program, "7"], check=True, capture_output=True, text=True).stdout
    example, *lines = text.splitlines()
    assert example.split() == ["example", "240", "240", "244", "240"], "the example in the text"
    columns = list(zip(*(map(int, line.split()) for line in lines)))
    numbers, graphs, bad, separable, no_direction, no_order, with_cube, no_cube = map(list, columns)
    assert numbers == list(range(8))
    assert graphs == GRAPHS, "the list of graphs changed"
    assert bad == [0] * 8, "a defect is not zero"
    assert separable == [1] * 8, "a pattern is not separable"
    assert no_direction == NO_DIRECTION and no_order == NO_ORDER, "the control did not fail as expected"
    assert no_cube == with_cube and sum(with_cube) == 1748, "the graphs with a cube"
    print("  %d graphs, all defects 0" % sum(graphs))
    print("  control: with a wrong rule U the identity fails, on %d graphs if directions are ignored, on %d if orders are ignored"
          % (sum(no_direction), sum(no_order)))
    print("  without the cube term it fails on %d graphs, the ones that contain a cube without the edge cd" % sum(no_cube))


if __name__ == "__main__":
    main()
