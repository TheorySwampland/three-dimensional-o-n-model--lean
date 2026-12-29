module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Contract
import Mathlib.Tactic.Ring

/-! # A common likelihood ratio from the two one-sided redraws -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open Finset
variable {U V K L : Type} [Fintype U] [Fintype V] [DecidableEq K] [DecidableEq L]

/-- Redraw the left ring using its marginal conditioned on its label. -/
def redrawLeft (a : U → K) (pu : U → ℝ) (p : U × V → ℝ) (x : U × V) : ℝ :=
  (pu x.1 / mass a pu (a x.1)) * mass a (fun u => p (u,x.2)) (a x.1)

/-- Redraw the right ring using its marginal conditioned on its label. -/
def redrawRight (b : V → L) (pv : V → ℝ) (p : U × V → ℝ) (x : U × V) : ℝ :=
  (pv x.2 / mass b pv (b x.2)) * mass b (fun v => p (x.1,v)) (b x.2)

private def leftMean (a : U → K) (pu : U → ℝ) (r : U × V → ℝ) (x : U × V) : ℝ :=
  mean a pu (fun u => r (u,x.2)) (a x.1)

private def rightMean (b : V → L) (pv : V → ℝ) (r : U × V → ℝ) (x : U × V) : ℝ :=
  mean b pv (fun v => r (x.1,v)) (b x.2)

omit [Fintype V] in
private theorem left_ratio (a : U → K) (pu : U → ℝ) (pv : V → ℝ) (p r : U × V → ℝ)
    (hr : ∀ x, p x = pu x.1 * pv x.2 * r x) (x : U × V) :
    redrawLeft a pu p x = (pu x.1 * pv x.2) * leftMean a pu r x := by
  simp only [redrawLeft, leftMean, mean, mass, weighted, smul_eq_mul, hr, div_eq_mul_inv]
  have he (u : U) : pu u * pv x.2 * r (u,x.2) = pv x.2 * (pu u * r (u,x.2)) := by ring
  simp_rw [he, ← mul_sum]
  ring

omit [Fintype U] in
private theorem right_ratio (b : V → L) (pu : U → ℝ) (pv : V → ℝ) (p r : U × V → ℝ)
    (hr : ∀ x, p x = pu x.1 * pv x.2 * r x) (x : U × V) :
    redrawRight b pv p x = (pu x.1 * pv x.2) * rightMean b pv r x := by
  simp only [redrawRight, rightMean, mean, mass, weighted, smul_eq_mul, hr,
    div_eq_mul_inv, mul_assoc, ← mul_sum]
  ring

private theorem mean_joint (a : U → K) (b : V → L) (pu : U → ℝ) (pv : V → ℝ)
    (r : U × V → ℝ) (x : U × V) :
    leftMean a pu (rightMean b pv r) x =
      mean (Prod.map a b) (fun y => pu y.1 * pv y.2) r (Prod.map a b x) := by
  let k := a x.1
  let l := b x.2
  have hf : fiber (Prod.map a b) (k,l) = (fiber a k) ×ˢ (fiber b l) := by
    ext y
    simp only [mem_fiber, Finset.mem_product, Prod.ext_iff]
    rfl
  change mean a pu (fun u => mean b pv (fun v => r (u,v)) l) k =
    mean (Prod.map a b) (fun y => pu y.1 * pv y.2) r (k,l)
  simp only [mean, weighted, smul_eq_mul, mass_prod, hf, sum_product, mul_inv]
  rw [mul_assoc (mass a pu k)⁻¹ (mass b pv l)⁻¹]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [mul_sum]
  exact sum_congr rfl fun v _ => by ring

private theorem contract_left [Fintype K] (a : U → K) (pu : U → ℝ) (pv : V → ℝ)
    (hu : ∀ u, 0 ≤ pu u) (hv : ∀ v, 0 ≤ pv v) (r : U × V → ℝ) :
    (∑ x, pu x.1 * pv x.2 * |leftMean a pu r x|) ≤ ∑ x, pu x.1 * pv x.2 * |r x| := by
  have hsum (F : U × V → ℝ) : (∑ x, pu x.1 * pv x.2 * |F x|) =
      ∑ v, pv v * ∑ u, pu u * |F (u,v)| := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  rw [hsum, hsum]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (mean_contract (f := a) hu (fun u => r (u,v))) (hv v)

/-- Errors of the two independent one-sided redraws on the same
joint law bound the error in its common two-label likelihood ratio. -/
theorem density_error [Fintype K] (a : U → K) (b : V → L) {pu : U → ℝ} {pv : V → ℝ}
    {p r : U × V → ℝ} (hu : ∀ u, 0 ≤ pu u) (hv : ∀ v, 0 ≤ pv v)
    (hr : ∀ x, p x = pu x.1 * pv x.2 * r x) :
    let f := Prod.map a b
    let q := fun x : U × V => pu x.1 * pv x.2
    (∑ x, q x * |r x - mean f q r (f x)|) ≤
      (∑ x, |p x - redrawLeft a pu p x|) + ∑ x, |p x - redrawRight b pv p x| := by
  dsimp only
  simp_rw [← mean_joint a b pu pv r, left_ratio a pu pv p r hr, right_ratio b pu pv p r hr]
  have hq (x : U × V) : 0 ≤ pu x.1 * pv x.2 := mul_nonneg (hu x.1) (hv x.2)
  have hsub (x : U × V) (s : ℝ) :
      |p x - pu x.1 * pv x.2 * s| = pu x.1 * pv x.2 * |r x - s| := by
    rw [hr x, ← mul_sub, abs_mul, abs_of_nonneg (hq x)]
  simp_rw [hsub]
  have he (x : U × V) : leftMean a pu r x - leftMean a pu (rightMean b pv r) x =
      leftMean a pu (fun y => r y - rightMean b pv r y) x :=
    (mean_sub a pu (fun u => r (u,x.2)) (fun u => rightMean b pv r (u,x.2)) (a x.1)).symm
  calc
    _ ≤ ∑ x, pu x.1 * pv x.2 * (|r x - leftMean a pu r x| +
        |leftMean a pu r x - leftMean a pu (rightMean b pv r) x|) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hq x)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, he]
      exact add_le_add le_rfl (contract_left a pu pv hu hv _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
