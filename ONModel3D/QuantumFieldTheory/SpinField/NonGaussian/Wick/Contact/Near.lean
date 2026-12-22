module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the terms in the cover before applying near-pair factorization.
The resulting pair test has a uniform bound even as the number of cells
increases. Its two crossed pairings are kept separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact

open Critical MeasureTheory QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply moment_product)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor clusterTensor_apply)

variable {μ : FieldLaw 2} {S : MomentFamily 2} {f : RealTest} {r : ℝ}

def tensor (f g : RealTest) : Test 2 2 := productTest ![f,g]

theorem tensor_apply (f g : RealTest) (x : Config 2 2) :
    tensor f g x = (f (x 0) * g (x 1) : ℝ) := by
  rw [tensor, productTest_apply, Fin.prod_univ_two]
  rfl

private theorem tensor_moment (hm : RepresentsMoments μ S) (i : Fin (2 : ℕ+)) (f g : RealTest) :
    S 2 (fun _ => i) (tensor f g) = (pairMoment μ i f g : ℂ) := by
  rw [tensor, moment_product hm, mixedMoment]
  simp only [Fin.prod_univ_two]
  rfl

private theorem pairMoment_sum (hm : RepresentsMoments μ S) (i : Fin (2 : ℕ+)) (g : RealTest)
    (p : Site → RealTest) (s : Finset Site) :
    ∑ k ∈ s, pairMoment μ i (p k) g = pairMoment μ i (∑ k ∈ s, p k) g := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← tensor_moment hm i]
  rw [← map_sum]
  congr 1
  apply SchwartzMap.ext
  intro x
  simp only [sum_apply, tensor_apply, Finset.sum_mul, Complex.ofReal_sum]

private theorem loss_eq_gap (hm : RepresentsMoments μ S) (i : Fin (2 : ℕ+)) (p q f : RealTest) :
    loss μ i p q f f = 2 * (pairMoment μ i p f * pairMoment μ i q f) -
      (clusterGap S (fun _ => i) (fun _ => i) (tensor p q) (tensor f f) 0).re := by
  let l := fun _ : Fin 2 => i
  have hl : Fin.append l l = fun _ => i := by funext j; fin_cases j <;> rfl
  have ht : clusterTensor (tensor p q) (tensor f f) 0 = productTest ![p,q,f,f] := by
    apply SchwartzMap.ext
    intro x
    simp only [clusterTensor_apply, tensor_apply, productTest_apply, sub_zero,
      Fin.prod_univ_four, ← Complex.ofReal_mul, mul_assoc]
    rfl
  have h₄ : mixedMoment μ (fun j : Fin 4 => componentTest i (![p,q,f,f] j)) =
      ∫ ω, ω (componentTest i p) * ω (componentTest i q) * ω (componentTest i f) *
        ω (componentTest i f) ∂μ.toMeasure := by
    simp only [mixedMoment, Fin.prod_univ_four]
    rfl
  refine (loss_eq μ i p q f f).trans ?_
  rw [clusterGap, ht, hl, moment_product hm, tensor_moment hm, tensor_moment hm]
  simp only [h₄, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re]
  ring

private theorem gap_sum (S : MomentFamily 2) (i : Fin (2 : ℕ+)) (p : Site → Test 2 2)
    (s : Finset Site) (g : Test 2 2) :
    ∑ k ∈ s, (clusterGap S (fun _ => i) (fun _ => i) (p k) g 0).re =
      (clusterGap S (fun _ => i) (fun _ => i) (∑ k ∈ s, p k) g 0).re := by
  have ht : clusterTensor (∑ k ∈ s, p k) g 0 =
      ∑ k ∈ s, clusterTensor (p k) g 0 := by
    apply SchwartzMap.ext
    intro x
    simp only [clusterTensor_apply, sum_apply, Finset.sum_mul]
  rw [← Complex.re_sum]
  simp only [clusterGap, ht, map_sum, Finset.sum_sub_distrib, Finset.sum_mul]

namespace Window

variable (w : Window f r)

/-- This joint test includes all pairs of cells that can meet. -/
def cut : Test 2 2 := ∑ k ∈ w.sites, tensor (w.cell k) (w.neighbors k)

theorem near {R s : ℕ} (hR : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (R : ℝ)) (hr : 4 * r ≤ (s : ℝ)⁻¹)
    (hf : ∀ x, 0 ≤ f x) :
    NearPair s R (SchwartzMap.seminorm ℝ 0 0 f ^ 2) w.cut := by
  have hex (x : Config 2 2) (hx : w.cut x ≠ 0) :
      ∃ k ∈ w.sites, w.cell k (x 0) ≠ 0 ∧ w.neighbors k (x 1) ≠ 0 := by
    rw [cut, sum_apply] at hx
    obtain ⟨k, hk, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [tensor_apply, Ne, Complex.ofReal_eq_zero] at h
    exact ⟨k, hk, mul_ne_zero_iff.mp h⟩
  constructor
  · intro x
    have hB (y) : f y ≤ SchwartzMap.seminorm ℝ 0 0 f :=
      (le_abs_self _).trans (SchwartzMap.norm_le_seminorm ℝ f y)
    rw [cut, sum_apply]
    calc
      _ ≤ ∑ k ∈ w.sites, w.cell k (x 0) * f (x 1) := by
        apply norm_sum_le_of_le
        intro k _
        rw [tensor_apply, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (w.nonneg _ _) (w.neighbors_nonneg _ _))]
        exact mul_le_mul_of_nonneg_left (w.neighbors_le _ _) (w.nonneg _ _)
      _ = f (x 0) * f (x 1) := by rw [← Finset.sum_mul, w.sum_apply_eq]
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul (hB _) (hB _) (hf _) (apply_nonneg _ _)
  · intro x hx
    obtain ⟨k, hk, h, _⟩ := hex x hx
    exact hR _ (subset_tsupport _ (((w.nonneg k _).lt_of_ne h.symm).trans_le
      (w.cell_le hk _)).ne')
  · intro x hx
    obtain ⟨k, _, h₁, h₂⟩ := hex x hx
    have ha := Metric.mem_closedBall.mp (w.support k (subset_tsupport _ h₁))
    have hb := Metric.mem_closedBall.mp (w.neighbors_support k (subset_tsupport _ h₂))
    exact (dist_triangle_right _ _ (w.center k)).trans (by linarith)

theorem loss_le (hm : RepresentsMoments μ S) (i : Fin (2 : ℕ+)) (ε : ℝ)
    (hp : ∀ k, 0 ≤ pairMoment μ i (w.cell k) f)
    (hs : ∀ k, pairMoment μ i (w.neighbors k) f ≤ ε) :
    (∑ k ∈ w.sites, loss μ i (w.cell k) (w.neighbors k) f f) ≤
      2 * (pairMoment μ i f f * ε) +
        ‖clusterGap S (fun _ => i) (fun _ => i) w.cut (tensor f f) 0‖ := by
  have h : (∑ k ∈ w.sites, pairMoment μ i (w.cell k) f * pairMoment μ i (w.neighbors k) f) ≤
      pairMoment μ i f f * ε := by
    refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hs k) (hp k)).trans_eq ?_
    rw [← Finset.sum_mul, pairMoment_sum hm, w.sum]
  simp_rw [loss_eq_gap hm, Finset.sum_sub_distrib, ← Finset.mul_sum, gap_sum]
  rw [sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by norm_num))
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _))

end Window
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact
end
