module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Prediction
import Mathlib.Tactic.Positivity

/-! The exponential rate of the ordinary comparison is unchanged when its stationary moment uses the geometric bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price

open Filter Asymptotics Finset PowerSeries Real WordJet
open Meet (PositiveScale window depth)
open Meet.Graph (Slot Growth Control Transfer magnetic)
open scoped Classical Topology

variable {ι : Type} {l : Filter ι} {a z g : ι → ℝ} {t : ι → Table}
    {B K L c H γ : ℝ} {D : ℕ}

variable (h : Program l a D t z L B K c H)

include h in
theorem Program.transfer (ha : PositiveScale l a) :
    Transfer l a (fun i => magnetic (t i) (z i) (2*B)) (L*log (2*B*(1+K))) c D := by
  let u := fun i => magnetic (t i) (z i) (2*B)
  have hb : 1 ≤ 2*B := one_le_mul_of_one_le_of_one_le one_le_two h.one
  have hu (i) : 1 ≤ (u i).cost :=
    one_le_mul_of_one_le_of_one_le one_le_two
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le_two hb))
  have hk := one_le_mul_of_one_le_of_one_le hb (le_add_of_nonneg_right h.localCost)
  have hc := h.control ha
  refine ⟨hc,?_⟩
  filter_upwards [prediction ha (h.growth ha) hc hu,h.length,h.stationary] with i hp hl hs
  refine ⟨hp,?_⟩
  have hv := mul_le_mul_of_nonneg_right hl (log_nonneg hk)
  rw [mul_right_comm L] at hv
  have ht := Real.exp_le_exp.mpr hv
  rw [Real.exp_natCast_mul,Real.exp_log (zero_lt_one.trans_le hk)] at ht
  rw [abs_sub_comm]
  apply hs.total.trans
  rw [sub_eq_add_neg,Real.exp_add,neg_mul]
  exact mul_le_mul_of_nonneg_right ht (exp_pos _).le

include h in
theorem Program.slots {u : ι → Slot} (ha : PositiveScale l a)
    (hu : ∀ i, magnetic (t i) (z i) (2*B) = u i) :
    Growth l a u ∧ Transfer l a u (L*log (2*B*(1+K))) c D := by
  rw [← show (fun i => magnetic (t i) (z i) (2*B)) = u from funext hu]
  exact ⟨h.growth ha,h.transfer ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price
end
