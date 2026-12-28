module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Labels.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Regular

/-! An ordinary record supplies the two charge histories. Their
ratio is tested against a single threshold, chosen before the
distance between the two records or the intact enlargement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix

open Filter NonGaussian NonGaussian.Budget StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked.Series (indices)
open NonGaussian.Threshold (free_at_chi)
open Label.Production (periodic_power)

variable {α : ℝ}

theorem loss (hα : 0 < α) (hα' : α < 1/2) :
    ∃ ε > (0:ℝ), ∀ l ≥ 4, Loss (logPrice l) relative
      (indices (dyadicLog (X betaChi)) (1+α)) ε := by
  let ρ := 3-α/2
  have h₀ : 2 ≤ ρ := by unfold ρ; linarith only [hα']
  have hr : 0 ≤ ρ := zero_le_two.trans h₀
  have hr' : ρ < 3 := by unfold ρ; linarith only [hα]
  obtain ⟨F,hF,hreg⟩ := IntegerCharge.Growth.History.regular
    free_at_chi (by linarith only [hα] : 1 < 1+α) hr hr' (by unfold ρ; linarith only [hα])
  refine loss_of_labels hα ?_
  intro ξ hξ
  obtain ⟨ε,hε,N,_,he⟩ := periodic_power h₀ hr' hF hξ
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop N] with L hL
  obtain ⟨H,hH,h⟩ := he L hL
  refine ⟨H,hH,?_⟩
  intro l B i j k hl hl' hs hd hi hj hq
  obtain ⟨ht,hgap,hdiv,hpow⟩ := Sparse.dyadic_pair
    (by omega : 10 ≤ j-i) (by omega : i+(j-i)=j)
  exact h (j-i) j (2^i) (2^k) l B hl hl' hs ht hgap hdiv hpow
    (hreg i hi) (hreg j hj) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
