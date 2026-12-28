module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Leg.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two orientations in the tangential coordinate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}

open Step.Jump
variable {s t : ℝ}

/-- Flip only the horizontal tangent coordinate, so the two panels can be
tested using the same geometric inequalities. No symmetry of S is needed. -/
def view (j : Side) (z : ℂ) : ℂ := ⟨-along j z,z.im⟩

theorem view_twice (j : Side) (z : ℂ) : view j (view j z) = z := by
  cases j <;> apply Complex.ext <;> simp [view,along]

theorem view_norm (j : Side) (z : ℂ) : ‖view j z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  cases j <;> simp [Complex.sq_norm,Complex.normSq_apply,view,along]

theorem window_view (j : Side) (ha : Sweep.Window A) : Sweep.Window (view j ⁻¹' A) := by
  have hc : Continuous (view j) := by
    have he : view j = fun z => ((-along j z : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
      funext z
      apply Complex.ext <;> simp [view]
    rw [he]
    exact (Complex.continuous_ofReal.comp (along_continuous j).neg).add
      ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)
  refine ⟨ha.measurable.preimage hc.measurable,?_⟩
  obtain ⟨M,hM⟩ := ha.bounded.exists_norm_le
  exact isBounded_iff_forall_norm_le.mpr ⟨M,fun z hz =>
    (view_norm j z).symm.trans_le (hM _ hz)⟩

def oriented (j : Side) (r s : ℝ) := {panel r s with d := j}

theorem oriented_test (j : Side) (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) :
    Jump.Test (oriented j r s) := by
  have h := panel_test hr hs hu
  exact ⟨h.width,h.positive,h.thin,h.graph⟩

theorem oriented_zone (j : Side) : (oriented j r s).zone = view j ⁻¹' (panel r s).zone := by
  ext z
  simp [Frame.zone,Frame.x,Frame.y,oriented,panel,view,along,rise]

theorem oriented_band (j : Side) : (oriented j r s).band = view j ⁻¹' (panel r s).band := by
  ext z
  simp [Frame.band,Frame.zone,Frame.x,Frame.y,oriented,panel,view,along,rise]

theorem oriented_lower (j : Side) : (oriented j r s).lower = view j ⁻¹' (panel r s).lower := by
  ext z
  simp [Frame.lower,Frame.band,Frame.zone,Frame.x,Frame.y,oriented,panel,view,along,rise]

theorem oriented_upper (j : Side) : (oriented j r s).upper = view j ⁻¹' (panel r s).upper := by
  ext z
  simp [Frame.upper,Frame.band,Frame.zone,Frame.x,Frame.y,oriented,panel,view,along,rise]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg
end
