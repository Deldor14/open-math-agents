import OddShellFlanks

namespace StepEqual
open OddShellFlanks (leftC leftD)
def large : List Nat := [0, 2, 4, 6, 9, 10, 13, 16, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 38, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 62, 64, 69, 73, 75, 76, 77, 80, 84, 91, 93, 97, 100, 104, 106, 107, 108, 110, 111, 114, 116, 117, 122, 124, 125, 126, 130, 132, 137, 143, 146, 147, 150, 152, 156, 157, 159, 160, 161, 163, 168, 172, 175, 176, 177, 178, 179, 180, 181, 186, 198, 201, 202, 205, 208, 211, 212, 213, 214, 215, 217, 218, 219, 221, 222, 223, 224, 226, 227, 228, 230, 231, 234, 235, 236, 237, 238, 240, 241, 243, 244, 245, 246, 247, 248, 249, 254, 256, 261, 265, 267, 268, 269, 272, 276, 283, 285, 289, 292, 296, 298, 299, 300, 302, 303, 306, 308, 309, 314, 316, 317, 318, 322, 324, 329, 335, 338, 339, 342, 344, 348, 349, 351, 352, 353, 355, 360, 364, 367, 369, 371, 373]
def small : List Nat := [0, 2, 4, 6, 9, 13, 18, 20, 21, 22, 24, 25, 29, 31, 34, 35, 38, 44, 49, 51, 55, 56, 57, 59, 64, 65, 67, 70, 71, 73, 74, 75, 77, 81, 84, 88, 90, 97, 101, 104, 105, 106, 108, 112, 117, 119, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 138, 139, 142, 143, 145, 146, 147, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 161, 162, 165, 168, 171, 172, 175, 176, 177, 178, 179, 180, 181, 198, 201, 205, 210, 212, 213, 214, 216, 217, 221, 223, 226, 227, 230, 236, 241, 243, 247, 248, 249, 251, 256, 257, 259, 262, 263, 265, 266, 267, 269, 273, 276, 280, 282, 289, 293, 296, 297, 298, 300, 304, 309, 311, 316, 317, 318, 319, 320, 321, 322, 324, 325, 327, 328, 329, 330, 331, 334, 335, 337, 338, 339, 341, 342, 343, 344, 346, 347, 348, 350, 351, 352, 353, 354, 357, 360, 363, 364, 367, 369, 371, 373]

def attach (p c d : List Nat) (width q : Nat) :=
  c ++ p.map (q+·) ++ d.map (width+2*q-·)

def A := attach large leftC leftD 373 182
def B := attach small leftD leftC 373 182
def pack (xs : List Nat) (stride : Nat) :=
  xs.foldl (fun w i => w + 2^(20*stride*i)) 0
def rev (xs : List Nat) := xs.map (737-·)
def norm (xs : List Nat) := pack xs 1 * pack (rev xs) 1
def folded (xs : List Nat) :=
  (pack xs 1)^2 * pack (rev xs) 2 + (pack (rev xs) 1)^2 * pack xs 2
def digit (w j : Nat) := (w >>> (20*j)) % 1048576
def agree (v w n : Nat) := (List.range n).all fun j => digit v j % 5 == digit w j % 5
def step (s : List Nat) := (s.filter fun x => s.contains (x+3) && s.contains (x+6)).length

set_option exponentiation.threshold 80000
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sizes : A.length=341 ∧ B.length=340 := by decide
theorem distances : agree (norm A) (norm B) 737 = true := by decide
theorem short : agree (folded A) (folded B) 368 = true := by decide
theorem zero : digit (folded A) 1474 = 2*26789 ∧ digit (folded B) 1474 = 2*26364 := by decide
theorem steps : step A = 90 ∧ step B = 90 := by decide

#print axioms sizes
#print axioms distances
#print axioms short
#print axioms zero
#print axioms steps
end StepEqual
