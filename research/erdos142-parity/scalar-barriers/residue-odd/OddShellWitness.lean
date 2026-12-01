import Mathlib.Tactic

namespace OddShellWitness

-- Binary indicators packed in base 65536. Every folded coefficient is at
-- most twice 171 squared, so the integer products have no inter-digit carry.
def large : List Nat := [0, 2, 4, 6, 9, 10, 13, 16, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 38, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 62, 64, 69, 73, 75, 76, 77, 80, 84, 91, 93, 97, 100, 104, 106, 107, 108, 110, 111, 114, 116, 117, 122, 124, 125, 126, 130, 132, 137, 143, 146, 147, 150, 152, 156, 157, 159, 160, 161, 163, 168, 172, 174, 175, 176, 177, 178, 179, 181, 184, 188, 197, 198, 201, 204, 207, 208, 209, 210, 211, 213, 214, 215, 217, 218, 219, 220, 222, 223, 224, 226, 227, 230, 231, 232, 233, 234, 236, 237, 239, 240, 241, 242, 243, 244, 245, 250, 252, 257, 261, 263, 264, 265, 268, 272, 279, 281, 285, 288, 292, 294, 295, 296, 298, 299, 302, 304, 305, 310, 312, 313, 314, 318, 320, 325, 331, 334, 335, 338, 340, 344, 345, 347, 348, 349, 351, 356, 360, 363, 365, 367, 369]
def small : List Nat := [0, 2, 4, 6, 9, 13, 18, 20, 21, 22, 24, 25, 29, 31, 34, 35, 38, 44, 49, 51, 55, 56, 57, 59, 64, 65, 67, 70, 71, 73, 74, 75, 77, 81, 84, 88, 90, 97, 101, 104, 105, 106, 108, 112, 117, 119, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 138, 139, 142, 143, 145, 146, 147, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 161, 162, 165, 168, 171, 172, 174, 175, 176, 177, 178, 179, 181, 188, 197, 201, 206, 208, 209, 210, 212, 213, 217, 219, 222, 223, 226, 232, 237, 239, 243, 244, 245, 247, 252, 253, 255, 258, 259, 261, 262, 263, 265, 269, 272, 276, 278, 285, 289, 292, 293, 294, 296, 300, 305, 307, 312, 313, 314, 315, 316, 317, 318, 320, 321, 323, 324, 325, 326, 327, 330, 331, 333, 334, 335, 337, 338, 339, 340, 342, 343, 344, 346, 347, 348, 349, 350, 353, 356, 359, 360, 363, 365, 367, 369]

def pack (xs : List Nat) (stride : Nat) : Nat :=
  xs.foldl (fun w i => w + 2^(16*stride*i)) 0

def rev (xs : List Nat) : List Nat := xs.map (369-·)
def norm (xs : List Nat) := pack xs 1 * pack (rev xs) 1
def folded (xs : List Nat) :=
  (pack xs 1)^2 * pack (rev xs) 2 + (pack (rev xs) 1)^2 * pack xs 2
def digit (w j : Nat) := (w >>> (16*j)) % 65536

def samplesAgree (w v n : Nat) : Bool :=
  (List.range n).all fun j => digit w j % 5 == digit v j % 5

set_option exponentiation.threshold 20000
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem size_check : large.length = 171 ∧ small.length = 170 := by decide
theorem distances : samplesAgree (norm large) (norm small) 369 = true := by decide
theorem triples : samplesAgree (folded large) (folded small) 184 = true := by decide
theorem last_bin : (digit (folded large) 184 + 5 - digit (folded small) 184 % 5) % 5 = 4 := by decide
#print axioms distances
#print axioms triples
#print axioms last_bin
end OddShellWitness
