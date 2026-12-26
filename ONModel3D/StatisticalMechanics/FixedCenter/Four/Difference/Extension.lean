module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extend the coefficient readings to arbitrary profiles by keeping
the strengths nonnegative and the radii above one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open MeasureTheory Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

def strength (p : Profile N V E) (i : Side E) := max 0 (G.α p true i)
def size (p : Profile N V E) (i : Side E) := max (1/2) (radius p i)

theorem continuous_strength : Continuous (strength G) :=
  continuous_pi fun _ => continuous_const.max
    ((continuous_apply _).comp (View.continuous_α G true))

theorem continuous_size : Continuous (size (N := N) (V := V) (E := E)) :=
  continuous_pi fun i => continuous_const.max ((continuous_apply (i,true)).comp continuous_snd)

theorem size_pos (p : Profile N V E) (i : Side E) : 0 < size p i :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)

theorem regular (a : E → ℝ) {s : ℝ} (hs : 0 < s) (p : Profile N V E) :
    Leaf.RegularAt (strength G) (fun _ => a) (fun _ => s) size p :=
  ⟨(continuous_strength G).continuousAt, continuousAt_const, continuousAt_const,
    continuous_size.continuousAt, fun _ => le_max_left _ _, hs, size_pos _⟩

theorem strength_record (s : ℝ) (ω : Snapshot N V E) :
    strength G (View.record G s ω) = G.amp ω.1 true := by
  funext i
  rw [strength, amp_record, max_eq_right (show 0 ≤ G.amp ω.1 true i from norm_nonneg _)]

theorem size_record {s : ℝ} {ω : Snapshot N V E}
    (hT : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    size (View.record G s ω) = G.T ω.1 s ω.2 true := by
  funext i
  rw [size, radius_record, max_eq_right (hT i).1]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def terminal (a : E → ℝ) (s : ℝ) (p : Profile N V E) (i : Side E) :=
  Leaf.terminal G.u G.v (strength G p) a s (size p) i

def central (a : E → ℝ) (s : ℝ) (p : Profile N V E) (i : Side E) :=
  Leaf.central G.u G.v (strength G p) a s (size p) i

theorem continuous_terminal (a : E → ℝ) {s : ℝ} (hs : 0 < s) (i : Side E) :
    Continuous (fun p => terminal G a s p i) :=
  continuous_iff_continuousAt.mpr fun p => (regular G a hs p).terminal_cont G.u G.v i

theorem continuous_central (a : E → ℝ) {s : ℝ} (hs : 0 < s) (i : Side E) :
    Continuous (fun p => central G a s p i) :=
  continuous_iff_continuousAt.mpr fun p => (regular G a hs p).central_cont G.u G.v i

theorem terminal_record (a : E → ℝ) {s : ℝ} {ω : Snapshot N V E}
    (hT : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    terminal G a s (View.record G s ω) i = U G a s ω i := by
  rw [terminal, strength_record, size_record G hT, U]

theorem central_record (a : E → ℝ) {s : ℝ} {ω : Snapshot N V E}
    (hT : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    central G a s (View.record G s ω) i = W G a s ω i := by
  rw [central, strength_record, size_record G hT, W]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
