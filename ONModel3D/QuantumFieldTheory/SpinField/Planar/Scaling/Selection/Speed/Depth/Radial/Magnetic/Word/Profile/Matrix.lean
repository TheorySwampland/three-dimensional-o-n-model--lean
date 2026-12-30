module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Gram

/-! The Gram operation can be performed after restriction. This
also covers the empty template and the zero branch of the reciprocal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Meet Residue Residue.Restriction
open WordJet PowerSeries Arm
open Selection.Path.Series

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {v : FormalMultilinearSeries ℝ ℝ X} {p q : X → Direction}
    {I : Type} [Fintype I] [DecidableEq I] {A : X → Matrix I I Direction}

def matrix (v : FormalMultilinearSeries ℝ ℝ X) (A : X → Matrix I I Direction) :=
  Matrix.of fun i j => path v (fun x => A x i j)

theorem path_det (hv : v 0 = 0) (h : ∀ i j, Graded (fun x => A x i j)) :
    path v (fun x => (A x).det) = (matrix v A).det := by
  let c := fun σ : Equiv.Perm I => (↑(Equiv.Perm.sign σ) : ℤ)
  have hh (σ : Equiv.Perm I) : Graded (fun _ : X => (c σ : Direction)) := by
    simpa only [map_intCast] using (Graded.constant (X := X) ((c σ) : ℝ))
  have he (σ : Equiv.Perm I) : path v (fun _ => (c σ : Direction)) = c σ := by
    simpa only [map_intCast] using path_constant hv ((c σ) : ℝ)
  have hp (σ : Equiv.Perm I) := Graded.prod (s := univ) (fun i _ => h (σ i) i)
  simp only [Matrix.det_apply']
  rw [path_sum hv (fun σ _ => (hh σ).mul (hp σ))]
  refine sum_congr rfl fun σ _ => ?_
  rw [path_mul hv (hh σ) (hp σ),he,path_prod hv (fun i _ => h (σ i) i)]
  rfl

theorem path_adjugate (hv : v 0 = 0) (h : ∀ i j, Graded (fun x => A x i j)) (i j : I) :
    path v (fun x => (A x).adjugate i j) = (matrix v A).adjugate i j := by
  let B := fun x => (A x).updateRow j (Pi.single i 1)
  have hb (u w : I) : Graded (fun x => B x u w) := by
    by_cases hu : u = j
    · subst u
      by_cases hw : w = i
      · simp only [B,Matrix.updateRow_self,hw,Pi.single_eq_same]
        exact Graded.one
      simp only [B,Matrix.updateRow_self,Pi.single_eq_of_ne hw]
      exact Graded.zero
    simp only [B,Matrix.updateRow_ne hu]
    exact h u w
  have he : matrix v B = (matrix v A).updateRow j (Pi.single i 1) := by
    ext u w : 2
    by_cases hu : u = j
    · subst u
      by_cases hw : w = i
      · simp only [matrix,Matrix.of_apply,B,Matrix.updateRow_self,hw,Pi.single_eq_same,path_one hv]
      simp only [matrix,Matrix.of_apply,B,Matrix.updateRow_self,Pi.single_eq_of_ne hw,path_zero hv]
    simp only [matrix,Matrix.of_apply,B,Matrix.updateRow_ne hu]
  simpa only [Matrix.adjugate_apply,B] using (path_det hv hb).trans (congrArg Matrix.det he)

theorem path_inverse (hv : v 0 = 0) (h : ∀ i j, Graded (fun x => A x i j)) (i j : I) :
    path v (fun x => Arm.inverse (A x) i j) = Arm.inverse (matrix v A) i j := by
  simp only [Arm.inverse,Matrix.smul_apply,smul_eq_mul]
  rw [path_mul hv (Graded.determinant h).inv (Graded.adjugate h i j),
    path_inv hv (Graded.determinant h),path_det hv h,path_adjugate hv h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
