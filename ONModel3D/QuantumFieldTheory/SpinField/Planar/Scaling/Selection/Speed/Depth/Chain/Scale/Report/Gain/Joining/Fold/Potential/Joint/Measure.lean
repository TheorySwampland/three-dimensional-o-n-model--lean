module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Pass

/-! Bound the signed reading as a functional of the test at its available moment order. No squared density is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d : ℕ} {A B D E : ℝ}

variable {r : ℕ}

def Measures (p : Law X) (k r : ℕ) (A : ℝ) (U : X → Direction) : Prop :=
  ∀ {B : ℝ} {g : X → Direction}, BoundedJet p k r B g →
    testNorm k 1 (reading p U g) ≤ A*B

theorem Measures.change {h' : X → Direction} (h : Measures p k r A U) (hd : d ≤ k)
    (he : BoundedJet p k r E (fun x => g x - h' x)) :
    |coeff d (reading p U g) - coeff d (reading p U h')| ≤ A*E := by
  rw [← map_sub,← reading_sub]
  refine le_trans ?_ (h he)
  simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k 1 hd (reading p U (fun x => g x - h' x))

theorem Measures.cost (hu : Measures p k r A U) (hg : BoundedJet p k r B g)
    (hf : ∀ x, |f x| ≤ 1) :
    testNorm k 1 (covariance p U f g) ≤ 2*(A*B*A) := by
  have h₁ := hu (multiply hg hf)
  have h₂ : testNorm k 1 (reading p U (fun _ => 1)) ≤ A := by
    simpa only [mul_one] using hu (one_bound p k r)
  have h₃ := hu hg
  have h₄ : testNorm k 1 (reading p U (fun x => C (f x))) ≤ A := by
    simpa only [mul_one] using hu (test_bound p k r hf)
  have ha : 0 ≤ A*B := (apply_nonneg ..).trans h₁
  rw [two_mul,covariance]
  refine (map_sub_le_add (testNorm k 1) _ _).trans ?_
  exact add_le_add
    ((map_mul_le_mul _ _ _).trans (mul_le_mul h₁ h₂ (apply_nonneg ..) ha))
    ((map_mul_le_mul _ _ _).trans (mul_le_mul h₃ h₄ (apply_nonneg ..) ha))

theorem Measures.offset (hu : Measures p k r A U) (hf : ∀ x, |f x| ≤ 1)
    (a : Direction) (he : BoundedJet p k r E (fun x => g x - (h x + a))) :
    testNorm k 1 (covariance p U f g - covariance p U f h) ≤ 2*(A*E*A) := by
  rw [← erase _ _ _ _ _ a]
  exact hu.cost he hf


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
