import DirectionStability
import CubeCount
import Case252
import Case250
import Case246
import Case238
import Case222
import Case190
import Case126
import Case249
import Case245
import Case237
import Case221
import Case189
import Case125
import Case243
import Case235
import Case219
import Case187
import Case123
import Case231
import Case215
import Case183
import Case119
import Case207
import Case175
import Case111
import Case159
import Case95
import Case63
namespace CubeEight
private theorem supported : ∀ a b : Dir, a<b → maskOf a b=252 ∨ maskOf a b=250 ∨ maskOf a b=246 ∨ maskOf a b=238 ∨ maskOf a b=222 ∨ maskOf a b=190 ∨ maskOf a b=126 ∨ maskOf a b=249 ∨ maskOf a b=245 ∨ maskOf a b=237 ∨ maskOf a b=221 ∨ maskOf a b=189 ∨ maskOf a b=125 ∨ maskOf a b=243 ∨ maskOf a b=235 ∨ maskOf a b=219 ∨ maskOf a b=187 ∨ maskOf a b=123 ∨ maskOf a b=231 ∨ maskOf a b=215 ∨ maskOf a b=183 ∨ maskOf a b=119 ∨ maskOf a b=207 ∨ maskOf a b=175 ∨ maskOf a b=111 ∨ maskOf a b=159 ∨ maskOf a b=95 ∨ maskOf a b=63 := by decide +kernel

theorem sixDirectionStability : CubeEightStatement.stable := by
  intro G sub no a b lt fixed
  have cap : ∃ den rows, check (maskOf a b) den rows=true := by
    rcases supported a b lt with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact ⟨65536,rows252,checked252⟩
    · rw [h]; exact ⟨1,rows250,checked250⟩
    · rw [h]; exact ⟨1,rows246,checked246⟩
    · rw [h]; exact ⟨1,rows238,checked238⟩
    · rw [h]; exact ⟨1,rows222,checked222⟩
    · rw [h]; exact ⟨1,rows190,checked190⟩
    · rw [h]; exact ⟨1,rows126,checked126⟩
    · rw [h]; exact ⟨65536,rows249,checked249⟩
    · rw [h]; exact ⟨1,rows245,checked245⟩
    · rw [h]; exact ⟨1,rows237,checked237⟩
    · rw [h]; exact ⟨1,rows221,checked221⟩
    · rw [h]; exact ⟨1,rows189,checked189⟩
    · rw [h]; exact ⟨1,rows125,checked125⟩
    · rw [h]; exact ⟨1,rows243,checked243⟩
    · rw [h]; exact ⟨1,rows235,checked235⟩
    · rw [h]; exact ⟨1,rows219,checked219⟩
    · rw [h]; exact ⟨1,rows187,checked187⟩
    · rw [h]; exact ⟨1,rows123,checked123⟩
    · rw [h]; exact ⟨1,rows231,checked231⟩
    · rw [h]; exact ⟨1,rows215,checked215⟩
    · rw [h]; exact ⟨1,rows183,checked183⟩
    · rw [h]; exact ⟨1,rows119,checked119⟩
    · rw [h]; exact ⟨1,rows207,checked207⟩
    · rw [h]; exact ⟨1,rows175,checked175⟩
    · rw [h]; exact ⟨1,rows111,checked111⟩
    · rw [h]; exact ⟨1,rows159,checked159⟩
    · rw [h]; exact ⟨1,rows95,checked95⟩
    · rw [h]; exact ⟨1,rows63,checked63⟩
  obtain ⟨den,rows,ok⟩ := cap
  exact (graph_count sub).trans ((certificate_sound ok _ (square_free_of_graph no) (agrees_of_graph lt fixed)).trans_eq countWitness)
end CubeEight
