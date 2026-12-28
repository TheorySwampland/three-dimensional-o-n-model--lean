module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Parity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The affine microscopic source creates only a quadratic starting
error. No quadratic correction to that source has been made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning

open Filter
open scoped Topology

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : V → E} {D : V → V →L[ℝ] E}
    {r C K L q : ℝ} {B w : V} {Y y : E}

theorem Regular.taylor (h : Regular U D r C) (hb : ‖B‖ ≤ r) (hw : ‖w‖ ≤ K*q)
    (hr : K*q ≤ r) : ‖remainder U D B w‖ ≤ C*K^2*q^2 := by
  have hp := (norm_nonneg _).trans hw
  have ht := h.source hb hr (Y := 0) (by simpa using hp) hw
  have hz : remainder U D B 0 = 0 := by simp [remainder]
  rw [hz, sub_zero, sub_zero] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left hw (mul_nonneg h.nonneg hp)).trans ?_)
  exact le_of_eq (by ring)

/-- The coefficient of the microscopic weight is affine, while its
image under the input map generally is not. -/
def input (U : V → E) (D : V → V →L[ℝ] E) (B w : V) (Y y : E) : State E :=
  ⟨U (B + w), U B, Y, D B w, y⟩

theorem initial (h : Regular U D r C) (hb : ‖B‖ ≤ r) (hw : ‖w‖ ≤ K*q)
    (hr : K*q ≤ r) (hy : ‖Y-y‖ ≤ L*q^2) :
    ‖(input U D B w Y y).error‖ ≤ (C*K^2 + L)*q^2 := by
  have he : (input U D B w Y y).error = remainder U D B w - (Y-y) := by
    unfold State.error input remainder
    dsimp
    abel
  rw [he, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.taylor hb hw hr) hy)

theorem initial_parity {g : V →L[ℝ] V} {G : E →L[ℝ] E}
    (h : HasFDerivAt U (D B) B) (he : (G ∘ U) =ᶠ[𝓝 B] (U ∘ g))
    (hb : g B = B) (hw : g w = -w) (hy : G y = -y) (Y : E) :
    (input U D B w Y y).Parity G :=
  ⟨he.eq_of_nhds.trans (congrArg U hb), odd h he hb hw, hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning
