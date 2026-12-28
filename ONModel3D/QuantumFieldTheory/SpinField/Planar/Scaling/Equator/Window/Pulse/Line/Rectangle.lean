module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line.Packing
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First packing. A trial is a finite pair of probes on two
rectangles with depth D, length W and fixed separation two. Taking
a supremum in the extended reals requires neither attainment nor a
common bound on the number of output channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line

open Filter Real

def rate (Q : ℝ → ℝ → ℝ → Prop) (D : ℝ) : EReal :=
  ⨆ v : {a : ℝ // Q D (D ^ 2) a}, ((v.val / D ^ 2 : ℝ) : EReal)

/-- At spacing D²+20D, the information with previous copies is at
most C D^(1+ρ). F records the joint information on successive prefixes,
and R records the information with earlier probes on the same side. -/
def Copies (Q : ℝ → ℝ → ℝ → Prop) (C ρ : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ v : ℝ, Q D (D ^ 2) v → ∀ (W : ℝ) (n : ℕ), 0 < n →
    n * (D ^ 2 + 20 * D) ≤ W →
    ∃ F R : ℕ → ℝ, F 0 = 0 ∧ Q D W (F n) ∧
      ∀ i < n, F i + v ≤ F (i + 1) + R i ∧ R i ≤ C * D ^ (1 + ρ)

variable {Q : ℝ → ℝ → ℝ → Prop} {z β C ρ : ℝ}

theorem sample (hr : (z : EReal) ≤ limsup (rate Q) atTop) (hβ : 0 < β) :
    ∃ᶠ D : ℝ in atTop, ∃ v : ℝ, Q D (D ^ 2) v ∧ (z - β) * D ^ 2 ≤ v := by
  have hb : ((z - β : ℝ) : EReal) < limsup (rate Q) atTop :=
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self z hβ)).trans_le hr
  refine ((frequently_lt_of_lt_limsup (by isBoundedDefault) hb).and_eventually
    (eventually_gt_atTop 0)).mono ?_
  intro D h
  obtain ⟨v, hv⟩ := lt_iSup_iff.mp h.1
  exact ⟨v.val, v.property, ((lt_div_iff₀ (sq_pos_of_pos h.2)).mp
    (EReal.coe_lt_coe_iff.mp hv)).le⟩

/-- The depth can be fixed before the target width of the second
packing and its aspect ratio are chosen. -/
theorem rectangle (hz : 0 ≤ z) (hr : (z : EReal) ≤ limsup (rate Q) atTop)
    (hc : Copies Q C ρ) (hρ : ρ < 1) (hβ : 0 < β) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ W : ℝ in atTop,
      ∃ v : ℝ, Q D W v ∧ (z - 4 * β) * W ≤ v := by
  obtain ⟨D, ⟨v, hv, hv'⟩, hD, hg, hu⟩ := ((sample hr hβ).and_eventually
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * z / β)).and
      (power_loss hρ hβ C)))).exists
  have hD' := zero_lt_one.trans_le hD
  have hgap : z * (20 * D) ≤ β * D ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀' hβ).mp hg) hD'.le]
  have hpay : (z - 2 * β) * D ^ 2 ≤ v - C * D ^ (1 + ρ) := by
    rw [rpow_add hD', rpow_one]
    linarith only [hv', mul_le_mul_of_nonneg_left hu hD'.le]
  refine ⟨D, hD, ?_⟩
  filter_upwards [pack hz hβ (by positivity : 0 ≤ 2 * β) (sq_pos_of_pos hD')
    (by positivity : 0 ≤ 20 * D) le_rfl hgap hpay] with W hw
  obtain ⟨n, hn, hfit, hp⟩ := hw
  obtain ⟨F, R, hf, htest, hrow⟩ := hc D hD v hv W n hn (by simpa using hfit)
  have hle := row (v := v) (u := C * D ^ (1 + ρ)) (n := n) hf
    (fun i hi => (hrow i hi).1.trans (add_le_add le_rfl (hrow i hi).2))
  exact ⟨F n, htest, by linarith only [hle, hp]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line
end
