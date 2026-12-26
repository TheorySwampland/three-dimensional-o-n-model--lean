module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Error

/-! The radial weights in the long-time overlap may be removed at the
cost of a single one-layer error, by stationarity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

open FixedCenter.Large.Charge (integrable_of_continuous)
open Stationary (pair law)
variable {κ A δ : ℝ}

def signal (κ : ℝ) (z : Layer N L × Layer N L) :=
  Real.exp (κ*(⟪(normal z.1).val,(normal z.2).val⟫_ℝ-1))

theorem signal_le (hκ : 0 ≤ κ) (z : Layer N L × Layer N L) : signal κ z ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hi := sq_nonneg (dist (normal z.1) (normal z.2))
  rw [chord] at hi
  exact mul_nonpos_of_nonneg_of_nonpos hκ (by linarith only [hi])

theorem signal_integrable (N L : ℕ+) (β : ℝ) (hκ : 0 ≤ κ) (hm : 0 < m) :
    Integrable (signal κ) (pair N L β m) := by
  have := Stationary.pair_probability N L β hm
  have hn := measurable_subtypeVal.comp (Frame.measurable_normal (N := N) (L := L))
  have hs : Measurable (signal (N := N) (L := L) κ) :=
    Real.measurable_exp.comp (measurable_const.mul
      (((hn.comp measurable_fst).inner (hn.comp measurable_snd)).sub measurable_const))
  exact Integrable.of_bound hs.aestronglyMeasurable 1 (ae_of_all _ fun z =>
    (Real.norm_of_nonneg (Real.exp_pos _).le).le.trans (signal_le hκ z))

namespace Cover
variable (p : Cover N δ)

theorem entry_approx (μ : ℝ) (hA : 0 ≤ A) (hk : κ = A*(1-δ^2))
    (hκ : 0 ≤ κ) (z : Layer N L × Layer N L) :
    p.entry A 1 z ≤ μ^2 * signal κ z +
      (|‖layerMean z.1‖^2-μ^2| + |‖layerMean z.2‖^2-μ^2|)/2 := by
  let D := (|‖layerMean z.1‖^2-μ^2| + |‖layerMean z.2‖^2-μ^2|)/2
  have h : ‖layerMean z.1‖ * ‖layerMean z.2‖ ≤ μ^2 + D := by
    unfold D
    linarith only [sq_nonneg (‖layerMean z.1‖-‖layerMean z.2‖),
      le_abs_self (‖layerMean z.1‖^2-μ^2),le_abs_self (‖layerMean z.2‖^2-μ^2)]
  have hp : 0 ≤ signal κ z := (Real.exp_pos _).le
  exact (p.entry_le hA hk z).trans ((mul_le_mul_of_nonneg_right h hp).trans (by
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by unfold D; positivity) (signal_le hκ z))))

theorem upper (L : ℕ+) (β μ : ℝ) (hA : 0 ≤ A) (hk : κ = A*(1-δ^2))
    (hκ : 0 ≤ κ) (hm : 0 < m) :
    (∫ z, p.entry A 1 z ∂pair N L β m) ≤
      μ^2 * (∫ z, signal κ z ∂pair N L β m) + error N L β μ := by
  have := Stationary.pair_probability N L β hm
  have hc : Continuous (fun s : Layer N L => |‖layerMean s‖^2-μ^2|) :=
    ((Direction.continuous_mean.norm.fun_pow 2).sub continuous_const).abs
  have h₁ : Integrable (fun z => |‖layerMean z.1‖^2-μ^2|) (pair N L β m) :=
    integrable_of_continuous _ (hc.comp continuous_fst)
  have h₂ : Integrable (fun z => |‖layerMean z.2‖^2-μ^2|) (pair N L β m) :=
    integrable_of_continuous _ (hc.comp continuous_snd)
  have hs := (signal_integrable N L β hκ hm).const_mul (μ^2)
  have ht := (h₁.fun_add h₂).div_const 2
  refine (integral_mono (p.integrable_entry L β A hm one_pos)
    (hs.fun_add ht) (p.entry_approx μ hA hk hκ)).trans_eq ?_
  rw [integral_add hs ht, integral_div, integral_add h₁ h₂,
    Stationary.integral_fst β hm hc.measurable,Stationary.integral_snd β hm hc.measurable,
    add_self_div_two, integral_const_mul]
  rfl

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
