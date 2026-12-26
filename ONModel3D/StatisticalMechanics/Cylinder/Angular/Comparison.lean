module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Sum

/-! After summing the cap tests, the only remaining short-time payment
is the expectation of the squared layer displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

open Stationary (pair law)
open FixedCenter.Large.Charge (integrable_of_continuous)

variable {δ κ A q : ℝ}

namespace Cover
variable (p : Cover N δ)

theorem lower (L : ℕ+) (β : ℝ) (hm : 0 < m) (hA : 0 ≤ A) (hq : 0 < q) :
    square N L β - p.penalty A q * gap N L β m ≤
      ∫ z, p.entry A q z ∂pair N L β m := by
  have := Stationary.pair_probability N L β hm
  have hc : Continuous (fun x : Layer N L => ‖layerMean x‖^2) :=
    Direction.continuous_mean.norm.fun_pow 2
  have h₁ : Integrable (fun z => ‖layerMean z.1‖^2) (pair N L β m) :=
    integrable_of_continuous _ (hc.comp continuous_fst)
  have h₂ : Integrable (fun z => ‖layerMean z.2‖^2) (pair N L β m) :=
    integrable_of_continuous _ (hc.comp continuous_snd)
  have hd : Integrable (fun z => ‖layerMean z.1-layerMean z.2‖^2) (pair N L β m) :=
    integrable_of_continuous _ (((Direction.continuous_mean.comp continuous_fst).sub
      (Direction.continuous_mean.comp continuous_snd)).norm.fun_pow 2)
  have he := p.integrable_entry L β A hm hq
  have hh (z : Layer N L × Layer N L) :
      (‖layerMean z.1‖^2+‖layerMean z.2‖^2)/2 -
        p.penalty A q * ‖layerMean z.1-layerMean z.2‖^2 ≤ p.entry A q z :=
    sub_le_comm.mp (p.entry_bound hA hq z)
  have hu := integral_mono (((h₁.fun_add h₂).div_const 2).sub
    (hd.const_mul (p.penalty A q))) he hh
  simp only [Pi.sub_apply] at hu
  rw [integral_sub ((h₁.fun_add h₂).div_const 2) (hd.const_mul _), integral_div,
    integral_add h₁ h₂, integral_const_mul, Stationary.integral_fst β hm hc.measurable,
    Stationary.integral_snd β hm hc.measurable, add_self_div_two] at hu
  exact hu

theorem comparison (L : ℕ+) (hβ : 0 ≤ β) (hj : 0 < j) (hjm : j ≤ m) (hA : 0 ≤ A) :
    (m:ℝ)/j * ((shift m j)^(-d N) *
        (square N L β - p.penalty A (shift m j) * gap N L β j)) -
      ((m:ℝ)/j - 1) * ((2:ℝ)^(-d N) * square N L β) ≤
    ∫ z, p.entry A 1 z ∂pair N L β m := by
  have hm := hj.trans_le hjm
  have hq := shift_pos hjm hm
  have h (a : p.centers) := gaussian_jensen L hβ hj hjm (p.w a) (project a.val A)
  simp only [tangent_dim] at h
  have he := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,p.sum_cost L β A hj hq,p.sum_mass,p.sum_cost L β A hm one_pos] at he
  refine le_trans (sub_le_sub ?_ le_rfl) he
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (p.lower L β hj hA hq)
    (by positivity)) (by positivity)

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
