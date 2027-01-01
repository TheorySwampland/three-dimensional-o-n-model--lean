module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Pass

/-! Two estimates on a product and its separate factors give a bound on the homogeneous covariance numerator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d r : ℕ} {A B D E : ℝ}


theorem of_coeff {v w : Direction}
    (h : ∀ j ≤ k, |coeff j v - coeff j w| ≤ E) :
    testNorm k 1 (v-w) ≤ ((k:ℝ)+1)*E := by
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one,map_sub]
  have ht := sum_le_card_nsmul (range (k+1)) (fun j => |coeff j v - coeff j w|) E
    (fun j hj => h j (mem_range_succ_iff.mp hj))
  simpa only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using ht

theorem product_error {v w x y : Direction}
    (hv : testNorm k 1 v ≤ A) (hx : testNorm k 1 x ≤ B)
    (h : testNorm k 1 (v-w) ≤ E) (g : testNorm k 1 (x-y) ≤ E) :
    testNorm k 1 (v*x-w*y) ≤ E*B+(A+E)*E := by
  have hw : testNorm k 1 w ≤ A+E := by
    have he := (map_sub_le_add (testNorm k 1) v (v-w)).trans (add_le_add hv h)
    rwa [sub_sub_cancel] at he
  have he : 0 ≤ E := (apply_nonneg ..).trans h
  have ha : 0 ≤ A+E := (apply_nonneg ..).trans hw
  rw [show v*x-w*y = (v-w)*x+w*(x-y) by ring]
  exact (map_add_le_add _ _ _).trans (add_le_add
    ((map_mul_le_mul _ _ _).trans (mul_le_mul h hx (apply_nonneg ..) he))
    ((map_mul_le_mul _ _ _).trans (mul_le_mul hw g (apply_nonneg ..) ha)))

def price (A B E : ℝ) := 2*(E*A+(A*B+E)*E)

theorem compare {T G : Y → Direction} {v : Y → ℝ}
    (hu : Measures p k r A U) (hg : BoundedJet p k r B g)
    (hf : ∀ x, |f x| ≤ 1)
    (hm : testNorm k 1 (reading p U (fun x => g x*C (f x)) -
      reading q T (fun y => G y*C (v y))) ≤ E)
    (h₀ : testNorm k 1 (reading p U (fun _ => 1) - reading q T (fun _ => 1)) ≤ E)
    (h₁ : testNorm k 1 (reading p U g - reading q T G) ≤ E)
    (h₂ : testNorm k 1 (reading p U (fun x => C (f x)) - reading q T (fun y => C (v y))) ≤ E) :
    testNorm k 1 (covariance p U f g - covariance q T v G) ≤ price A B E := by
  have h₃ := product_error (hu (multiply hg hf))
    (show testNorm k 1 (reading p U (fun _ => 1)) ≤ A by
      simpa only [mul_one] using hu (one_bound p k r)) hm h₀
  have h₄ := product_error (hu hg)
    (show testNorm k 1 (reading p U (fun x => C (f x))) ≤ A by
      simpa only [mul_one] using hu (test_bound p k r hf)) h₁ h₂
  unfold covariance price
  rw [two_mul,sub_sub_sub_comm]
  exact (map_sub_le_add _ _ _).trans (add_le_add h₃ h₄)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
