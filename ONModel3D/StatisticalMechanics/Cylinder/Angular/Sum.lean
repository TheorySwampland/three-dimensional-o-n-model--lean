module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Chord

/-! Finite cap sums under the actual two-layer law. All averaged
functions are integrable, including those involving the chosen Borel direction. -/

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

def square (N L : ℕ+) (β : ℝ) :=
  ∫ s, ‖layerMean s‖^2 ∂law N L β

namespace Cover
variable (p : Cover N δ)

def charge (L : ℕ+) (A q : ℝ) (a : p.centers) (z : Layer N L × Layer N L) :=
  factor L (p.w a) z * Real.exp (-(‖delta L (project a.val A) z‖^2)/(2*q))

theorem sum_charge (A q : ℝ) (z : Layer N L × Layer N L) :
    ∑ a : p.centers, p.charge L A q a z = p.entry A q z := by
  rw [entry,total,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [charge,factor,radial_apply,radial_apply,delta,packet]
  ring

theorem integrable_charge (L : ℕ+) (β A : ℝ) (hm : 0 < m) (hq : 0 < q) (a : p.centers) :
    Integrable (p.charge L A q a) (pair N L β m) := by
  have := Stationary.pair_probability N L β hm
  refine (integrable_of_continuous _ (continuous_factor L (p.w a))).mul_bdd
    (g := fun z => Real.exp (-(‖delta L (project a.val A) z‖^2)/(2*q))) (c := 1) ?_ ?_
  · have h := measurable_delta L (project a.val A)
    exact (Real.measurable_exp.comp ((h.norm.pow_const 2).neg.div_const _)).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem integrable_entry (L : ℕ+) (β A : ℝ) (hm : 0 < m) (hq : 0 < q) :
    Integrable (p.entry A q) (pair N L β m) := by
  rw [show (p.entry (L := L) A q) =
    (fun z => ∑ a, p.charge L A q a z) from funext fun z => (p.sum_charge A q z).symm]
  exact integrable_finsetSum _ fun a _ => p.integrable_charge L β A hm hq a

theorem sum_cost (L : ℕ+) (β A : ℝ) (hm : 0 < m) (hq : 0 < q) :
    ∑ a : p.centers, cost L (p.w a) (project a.val A) β m q =
      ∫ z, p.entry A q z ∂pair N L β m := by
  simp_rw [← p.sum_charge]
  rw [integral_finsetSum _ (fun a _ => p.integrable_charge L β A hm hq a)]
  rfl

theorem sum_mass (L : ℕ+) (β : ℝ) :
    ∑ a : p.centers, mass L β (p.w a) = square N L β := by
  have hi (a : p.centers) : Integrable (fun s => (radial L (p.w a) s)^2) (law N L β) :=
    integrable_of_continuous _ ((radial L (p.w a)).continuous.fun_pow 2)
  rw [square]
  unfold mass
  rw [← integral_finsetSum _ (fun a _ => hi a)]
  exact integral_congr_ae (ae_of_all _ fun s => by
    simp only [radial_apply,mul_pow,← Finset.mul_sum,p.sum_sq,mul_one])

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
