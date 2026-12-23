import CoverFour.Certificate.Coefficients

/-!
# Case 1: the polynomial `P₂`, no condition
-/

namespace CoverFour.Certificate

def idx1 : List (List ℕ) := [[0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10]]

def c1_0 : Blk := ⟨32, [[(68787636256, .negSucc 0), (2199091415072, .ofNat 1), (2251799881844768, .ofNat 1)], [(2148597794, .ofNat 1), (68720590882, .negSucc 0), (70368745291810, .negSucc 0), (2251799814799394, .ofNat 1)]],
  [[.ofNat 16, .ofNat 3], [.ofNat 16]]⟩
def c1_1 : Blk := ⟨512, [[(2214627360, .ofNat 1), (2199090399264, .negSucc 0), (70368811321376, .ofNat 1)], [(2214627360, .negSucc 0), (2199090397218, .ofNat 1)]],
  [[.ofNat 1, .ofNat 1], [.ofNat 2]]⟩
def c1_2 : Blk := ⟨512, [[(2182121504, .negSucc 0), (2199057891362, .ofNat 1), (2251799848321058, .negSucc 0), (2251799848323104, .ofNat 1)], [(68754112546, .negSucc 0), (68754114592, .ofNat 1), (70368778815520, .negSucc 0)]],
  [[.ofNat 1, .ofNat 0], [.ofNat 1]]⟩
def c1_3 : Blk := ⟨512, [[(2181105696, .ofNat 1), (2199056875554, .negSucc 0), (70368777797666, .ofNat 1), (70368777799712, .negSucc 0)], [(2181103650, .ofNat 1), (2181105696, .negSucc 0), (70368777799712, .ofNat 1)]],
  [[.ofNat 1, .ofNat 0], [.ofNat 1]]⟩
def c1_4 : Blk := ⟨1, [[(68755129408, .negSucc 0), (2199058908224, .ofNat 1), (2251799849337920, .ofNat 1)], [(2181104642, .negSucc 0), (2199056876546, .ofNat 1), (70368777798658, .ofNat 1)]],
  [[.ofNat 512, .negSucc 70], [.ofNat 512]]⟩
def c1_5 : Blk := ⟨512, [[(2199057892354, .negSucc 0), (2199057892416, .ofNat 1), (70368778814528, .negSucc 0), (2251799848322050, .ofNat 1)], [(2182120512, .negSucc 0), (68754113538, .ofNat 1)]],
  [[.ofNat 1, .ofNat 0], [.ofNat 1]]⟩
def c1_6 : Blk := ⟨512, [[(68721607682, .negSucc 0), (68721607744, .ofNat 1), (70368746308672, .negSucc 0), (2251799815816194, .ofNat 1)], [(2149614656, .ofNat 1), (68721607682, .negSucc 0), (2251799815816194, .ofNat 1), (2251799815816256, .negSucc 0)]],
  [[.ofNat 1, .ofNat 0], [.ofNat 1]]⟩
def c1_7 : Blk := ⟨512, [[(2148598848, .negSucc 0), (68720591874, .ofNat 1), (70368745292802, .negSucc 0), (70368745292864, .ofNat 1)], [(2148598786, .ofNat 1), (2148598848, .negSucc 0), (70368745292864, .ofNat 1), (2251799814800386, .negSucc 0)]],
  [[.ofNat 1, .ofNat 0], [.ofNat 1]]⟩
def c1_8 : Blk := ⟨512, [[(68787636225, .ofNat 1), (2199091415041, .negSucc 0), (2251799881844737, .ofNat 1)], [(68787636225, .negSucc 0), (2199091413057, .ofNat 1)]],
  [[.ofNat 1, .ofNat 1], [.ofNat 2]]⟩
def c1_9 : Blk := ⟨512, [[(68755130369, .ofNat 1), (2199058907201, .negSucc 0), (2251799849336897, .ofNat 1), (2251799849338881, .negSucc 0)], [(68755128385, .ofNat 1), (68755130369, .negSucc 0), (2251799849338881, .ofNat 1)]],
  [[.ofNat 1, .ofNat 0], [.ofNat 1]]⟩
def c1_10 : Blk := ⟨32, [[(2214627329, .negSucc 0), (2199090399233, .ofNat 1), (70368811321345, .ofNat 1)], [(2149613633, .negSucc 0), (68721606721, .ofNat 1), (70368746307649, .ofNat 1), (2251799815815233, .negSucc 0)]],
  [[.ofNat 16, .ofNat 3], [.ofNat 16]]⟩
def c1_11 : Blk := ⟨512, [[(68754114561, .negSucc 0), (2199057891393, .ofNat 1), (70368778813505, .negSucc 0), (70368778815489, .ofNat 1)], [(2182119489, .negSucc 0), (2182121473, .ofNat 1), (2251799848323073, .negSucc 0)]],
  [[.ofNat 1, .ofNat 0], [.ofNat 1]]⟩
def c1_12 : Blk := ⟨1, [[(68754113569, .ofNat 1), (2199057892385, .negSucc 0), (2251799848322081, .negSucc 0)], [(2182120481, .ofNat 1), (2199057892385, .negSucc 0), (70368778814497, .negSucc 0)]],
  [[.ofNat 832, .negSucc 248], [.ofNat 832]]⟩

def c1 : List Blk := [c1_0, c1_1, c1_2, c1_3, c1_4, c1_5, c1_6, c1_7, c1_8, c1_9, c1_10, c1_11, c1_12]

theorem case1 : check P2L (idx1.map sqs) 512 c1 = true := by decide +kernel

end CoverFour.Certificate
