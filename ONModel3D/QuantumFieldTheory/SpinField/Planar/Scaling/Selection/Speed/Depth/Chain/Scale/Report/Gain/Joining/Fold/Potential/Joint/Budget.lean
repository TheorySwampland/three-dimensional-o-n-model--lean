module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Covariance

/-! A bounded coarse observable does not increase the jet budget of the insertion. Two second moments suffice for the covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d : ℕ} {A B D E : ℝ}


open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

theorem multiply (h : BoundedJet p k j B g) (hf : ∀ x, |f x| ≤ 1) :
    BoundedJet p k j B (fun x => g x * C (f x)) := by
  unfold BoundedJet at *
  refine h.dom fun x => ?_
  dsimp only
  rw [abs_of_nonneg (apply_nonneg ..),abs_of_nonneg (apply_nonneg ..),mul_comm (g x),test_scale]
  exact mul_le_of_le_one_left (apply_nonneg ..) (hf x)

theorem one_bound (p : Law X) (k j : ℕ) : BoundedJet p k j 1 (fun _ => 1) := by
  refine Moment.uniform _ _ zero_le_one fun _ => ?_
  rw [abs_of_nonneg (apply_nonneg ..)]
  simp only [testNorm,radius_eq,sum_range_succ',coeff_one,realNorm_eq,Nat.succ_ne_zero,
    ↓reduceIte,abs_zero,zero_mul,sum_const_zero,zero_add,pow_zero,abs_one,mul_one,le_refl]

theorem test_bound (p : Law X) (k j : ℕ) (hf : ∀ x, |f x| ≤ 1) :
    BoundedJet p k j 1 (fun x => C (f x)) := by
  simpa only [one_mul] using multiply (one_bound p k j) hf

theorem cost (hu : BoundedJet p k 2 A U) (hg : BoundedJet p k 2 B g)
    (hf : ∀ x, |f x| ≤ 1) :
    testNorm k 1 (covariance p U f g) ≤ 2*(A*B*A) := by
  let a := reading p U (fun x => g x * C (f x))
  let b := reading p U (fun _ => 1)
  let c := reading p U g
  let d := reading p U (fun x => C (f x))
  have h₁ : testNorm k 1 a ≤ A*B := (hu.product (r := 1) (multiply hg hf)).average_le
  have h₂ : testNorm k 1 b ≤ A := by
    simpa only [b,reading,mul_one] using (hu.product (r := 1) (one_bound p k 2)).average_le
  have h₃ : testNorm k 1 c ≤ A*B := (hu.product (r := 1) hg).average_le
  have h₄ : testNorm k 1 d ≤ A := by
    simpa only [d,reading,mul_one] using (hu.product (r := 1) (test_bound p k 2 hf)).average_le
  have ha : 0 ≤ A*B := (apply_nonneg ..).trans h₁
  rw [two_mul]
  refine (map_sub_le_add (testNorm k 1) (a*b) (c*d)).trans ?_
  exact add_le_add
    ((map_mul_le_mul _ _ _).trans (mul_le_mul h₁ h₂ (apply_nonneg ..) ha))
    ((map_mul_le_mul _ _ _).trans (mul_le_mul h₃ h₄ (apply_nonneg ..) ha))

theorem cost_error (hu : BoundedJet p k 2 A U) (hf : ∀ x, |f x| ≤ 1)
    (a : Direction) (he : BoundedJet p k 2 E (fun x => g x - (h x + a))) :
    testNorm k 1 (covariance p U f g - covariance p U f h) ≤ 2*(A*E*A) := by
  rw [← erase _ _ _ _ _ a]
  exact cost hu he hf


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
