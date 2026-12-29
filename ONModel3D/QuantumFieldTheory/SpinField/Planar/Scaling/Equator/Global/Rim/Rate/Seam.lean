module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Seam.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Seam.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Initialization by a fixed slit in the lower half of the square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M q : ℝ}

private theorem shrink : 2*(ρ/2)^(1/16:ℝ) < 1 := by
  have hp : 0 ≤ ρ/2 := by norm_num [ρ]
  have hh : ρ/2 < (1/2:ℝ)^((16:ℕ):ℝ) := by
    rw [Real.rpow_natCast,ρ]
    norm_num
  have ht := Real.rpow_lt_rpow hp hh (by norm_num : (0:ℝ) < 1/16)
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)] at ht
  norm_num at ht
  linarith only [ht]

/-- A slit at half the width gives the coarse recurrence. The two
endpoint tests have the same aspect ratio as the initial test. -/
theorem seam (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hq : 0 < q) (hu : q ≤ 1/8000)
    (h : ∃ D : ℝ, 0 ≤ D ∧ ∀ {s : ℝ} {A C T : Set ℂ}, 0 < s →
      Sweep.Window A → Sweep.Window C → Sweep.Window T → SlitData q s A C T →
      charge S A C T ≤ D + 2*G S (ρ*s) (ρ*s/8) (q*(ρ*s))) :
    Seam (G S) q := by
  obtain ⟨D,hD,hd⟩ := h
  have h₁ : q ≤ 1 := by linarith only [hu]
  refine ⟨ρ/2,D + 8*|M|,by norm_num [ρ],shrink,by positivity,?_,?_⟩
  · intro r hr hl
    have h' := mul_le_of_le_one_right (show 0 ≤ 8*|M| by positivity)
      (pow_le_one₀ hr.le hl (n := 2))
    exact (Area.G_le hs hr hq h₁).trans (h'.trans (le_add_of_nonneg_left hD))
  intro r hr
  refine Seam.finite hs he hr hq h₁ ?_
  intro l
  obtain ⟨p⟩ := Seam.slit hr hq hu (T := Flat.room l l \ Flat.room r r)
    (Set.disjoint_left.mpr fun _ hz h => hz.2 h)
  have h' := hd (half_pos hr) (Flat.window_bar ..) (Flat.window_bottom ..)
    ((Flat.window_room ..).sdiff (Flat.window_room ..)) p
  rw [show ρ/2*r = ρ*(r/2) by ring]
  exact h'.trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
