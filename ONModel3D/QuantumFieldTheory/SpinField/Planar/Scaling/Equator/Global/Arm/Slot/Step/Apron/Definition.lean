module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Geometry
import Mathlib.Tactic.Linarith

/-! # A fixed quadratic addition to a horizontal tube

The tube is translated down by its own radius, so the upper
straight edge stays at height zero. The test on its outer side is
independent of that radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

variable {N L a c u : ℝ} {J Y : Set ℂ}

def tube' (r L : ℝ) := {z : ℂ | z + (r:ℂ)*Complex.I ∈ tube r (-(2*L)) 0}

def W (N L : ℝ) := {z : ℂ | -L < z.re ∧ z.re < 0 ∧
    0 ≤ z.im ∧ z.im ≤ (36/N)*z.re^2}

theorem window_tube' (r L : ℝ) : Sweep.Window (tube' r L) := by
  have h := window_tube r (-(2*L)) 0
  refine ⟨h.measurable.preimage (measurable_id.add measurable_const),?_⟩
  obtain ⟨R,hR⟩ := h.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖(r:ℂ)*Complex.I‖,?_⟩
  intro z hz
  have ht := norm_sub_le (z + (r:ℂ)*Complex.I) ((r:ℂ)*Complex.I)
  rw [add_sub_cancel_right] at ht
  exact ht.trans (add_le_add (hR _ hz) le_rfl)

theorem window_W (N L : ℝ) : Sweep.Window (W N L) := by
  have hx := Complex.continuous_re.measurable
  have hy := Complex.continuous_im.measurable
  refine ⟨(measurableSet_lt measurable_const hx).inter ((measurableSet_lt hx measurable_const
    ).inter ((measurableSet_le measurable_const hy).inter
      (measurableSet_le hy (continuous_const.mul (Complex.continuous_re.pow 2)).measurable))),
    isBounded_iff_forall_norm_le.mpr ⟨L + |36/N| * L^2,?_⟩⟩
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  have he : |z.re| ≤ L := by rw [abs_of_neg h₂]; linarith only [h₁]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add he ?_)
  rw [abs_of_nonneg h₃]
  have hp := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hp
  exact h₄.trans (mul_le_mul (le_abs_self _) hp (sq_nonneg _) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron
end
