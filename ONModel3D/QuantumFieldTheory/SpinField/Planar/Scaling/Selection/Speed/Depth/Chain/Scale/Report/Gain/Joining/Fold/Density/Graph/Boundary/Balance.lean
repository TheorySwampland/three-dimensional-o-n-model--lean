module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Analytic
import Mathlib.Tactic.NormNum

/-! A comparison across one marked step sums the individual periods of that step. Its normalized sum equals the identity only at the central table. Retain its inverse at positive orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

open Filter Network
open Chart.Phase (along geometric)
open scoped Topology _root_.Ring

variable {H G W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Col" => G →L[ℝ] W
local notation "Mtx" => W →L[ℝ] W
local notation "Op" => G →L[ℝ] G
local notation "Act" => (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W
open Finset

def slope (θ : ℝ) (k : ℕ) (B : Op) : Op :=
  (k:ℝ)⁻¹ • ∑ i ∈ range k, recover θ (-(i:ℤ)) (charges θ (1+B))

def mean (θ : ℝ) (k : ℕ) (B : Op) : Op :=
  1 + slope θ k B * B

theorem mean_zero (θ : ℝ) (k : ℕ) : mean θ k (0 : G →L[ℝ] G) = 1 := by
  rw [mean,mul_zero,add_zero]

theorem mean_eq {θ : ℝ} {B : Op} {k : ℕ} (hk : k ≠ 0) (hu : IsUnit (1+B))
    (he : ∀ i, recover θ i (charges θ (1+B)) = geometric (1+B) i) :
    mean θ k B = (k:ℝ)⁻¹ • ∑ i ∈ range k, along (1+B) (-(i:ℤ)) := by
  simp only [mean,slope,he,Chart.Phase.along_eq hu,add_sub_cancel_left,
    sum_add_distrib,sum_const,card_range,← sum_mul,smul_add,smul_mul_assoc]
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hk)]

def balance (θ : ℝ) (k : ℕ) (Z : Col) (B : Op) : Col :=
  -(Z.comp ((mean θ k B)⁻¹ʳ.comp (slope θ k B)))

theorem balance_mul {θ : ℝ} {B : Op} {k : ℕ} (hu : IsUnit (mean θ k B)) (Z : Col) :
    Z + (balance θ k Z B).comp B = Z.comp (mean θ k B)⁻¹ʳ := by
  have hx : (mean θ k B)⁻¹ʳ + (mean θ k B)⁻¹ʳ * slope θ k B * B = 1 := by
    have he := _root_.Ring.inverse_mul_cancel _ hu
    simpa only [show mean θ k B = 1 + slope θ k B * B from rfl,mul_add,mul_one,
      mul_assoc] using he
  have hz := congrArg (fun M : Op => Z.comp M) hx
  change Z.comp ((mean θ k B)⁻¹ʳ + (mean θ k B)⁻¹ʳ * slope θ k B * B) = Z at hz
  rw [ContinuousLinearMap.comp_add] at hz
  rw [balance,ContinuousLinearMap.neg_comp,← sub_eq_add_neg]
  exact sub_eq_iff_eq_add.mpr hz.symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {o : V}
    [CompleteSpace G] {M : V → G →L[ℝ] G} {Z : V → G →L[ℝ] W}

theorem slope_analytic {θ : ℝ} (ht : θ ∈ Set.Ioo (0:ℝ) 1) (k : ℕ)
    (hm : AnalyticAt ℝ M o) (h₀ : M o = 0) :
    AnalyticAt ℝ (fun x => slope θ k (M x)) o := by
  have h : AnalyticAt ℝ (fun x => 1 + M x) o := analyticAt_const.add hm
  have hx := (charges_one (period_small G ht)).comp_of_eq h (by rw [h₀,add_zero])
  exact (analyticAt_const (v := (k:ℝ)⁻¹)).smul (Finset.analyticAt_fun_sum _ fun i _ =>
    compose_layer hx (recover θ (-(i:ℤ))))

theorem mean_analytic {θ : ℝ} (ht : θ ∈ Set.Ioo (0:ℝ) 1) (k : ℕ)
    (hm : AnalyticAt ℝ M o) (h₀ : M o = 0) :
    AnalyticAt ℝ (fun x => mean θ k (M x)) o :=
  analyticAt_const.add ((slope_analytic ht k hm h₀).mul hm)

theorem balance_analytic {θ : ℝ} (ht : θ ∈ Set.Ioo (0:ℝ) 1) (k : ℕ)
    (hm : AnalyticAt ℝ M o) (h₀ : M o = 0) (hz : AnalyticAt ℝ Z o) :
    AnalyticAt ℝ (fun x => balance θ k (Z x) (M x)) o := by
  have hu : IsUnit (mean θ k (M o)) := by rw [h₀,mean_zero]; exact isUnit_one
  exact (Chart.analytic_comp hz (Chart.analytic_comp
    (analytic_inverse (mean_analytic ht k hm h₀) hu) (slope_analytic ht k hm h₀))).neg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
