module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Split

/-! Restrict a graded family of directional series to one centered
formal arc. The choice of multilinear representative drops out, and
multiplication is the Cauchy product on the arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Meet Residue Residue.Restriction
open WordJet PowerSeries Arm
open Selection.Path.Series

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {v : FormalMultilinearSeries ℝ ℝ X} {p q : X → Direction}

def path (v : FormalMultilinearSeries ℝ ℝ X) (p : X → Direction) : Direction :=
  PowerSeries.mk ((Arm.represent p).comp v).coeff

theorem path_coeff (k : ℕ) : coeff k (path v p) = ((Arm.represent p).comp v).coeff k :=
  coeff_mk _ _

theorem path_mass (hp : Graded p) : coeff 0 (path v p) = coeff 0 (p 0) := by
  rw [path_coeff,FormalMultilinearSeries.coeff,FormalMultilinearSeries.comp_coeff_zero',
    ← hp.diagonal]

theorem path_diag (hv : v 0 = 0) (P : FormalMultilinearSeries ℝ X ℝ)
    (h : ∀ k x, P k (fun _ => x) = coeff k (p x)) (k : ℕ) :
    coeff k (path v p) = (P.comp v).coeff k := by
  have hp : Graded p := fun n => ⟨P n,h n⟩
  rw [path_coeff]
  exact comp_of_diagonal (fun n x => (hp.diagonal n x).trans (h n x).symm) hv k

theorem path_constant (hv : v 0 = 0) (a : ℝ) : path v (fun _ => C a) = C a := by
  let P := constFormalMultilinearSeries ℝ X a
  have h (k : ℕ) (x : X) : P k (fun _ => x) = coeff k (C a) := by
    cases k <;> simp [P]
  ext k
  rw [path_diag hv P h]
  unfold P
  rw [Reference.Kernel.const_comp,FormalMultilinearSeries.coeff]
  cases k <;> simp

theorem path_zero (hv : v 0 = 0) : path v (fun _ => 0) = 0 := by
  simpa only [map_zero] using path_constant hv 0

theorem path_one (hv : v 0 = 0) : path v (fun _ => 1) = 1 := by
  simpa only [map_one] using path_constant hv 1

theorem path_add (hv : v 0 = 0) (hp : Graded p) (hq : Graded q) :
    path v (fun x => p x + q x) = path v p + path v q := by
  let P := Arm.represent p + Arm.represent q
  have h (k : ℕ) (x : X) : P k (fun _ => x) = coeff k (p x + q x) := by
    simp only [P,FormalMultilinearSeries.add_apply,_root_.add_apply,hp.diagonal,hq.diagonal,map_add]
  ext k
  rw [path_diag hv P h]
  unfold P
  rw [Reference.Kernel.sum_comp,map_add,path_coeff,path_coeff]
  rfl

theorem path_mul (hv : v 0 = 0) (hp : Graded p) (hq : Graded q) :
    path v (fun x => p x * q x) = path v p * path v q := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let P := fun _ : Unit => B.compFormalMultilinearSeries (Arm.represent p)
  let Q := fun _ : Unit => Arm.represent q
  have h (k : ℕ) (x : X) : apply P Q () k (fun _ => x) = coeff k (p x * q x) := by
    rw [apply_diag,productTerm,coeffApply,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun i _ => ?_
    rw [← hp.diagonal i x,← hq.diagonal (k-i) x]
    rfl
  ext k
  rw [path_diag hv (apply P Q ()) h,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (apply P Q ()).comp v k (fun _ => 1) = _
  rw [apply_comp P Q (v := fun _ => v) (fun _ => hv),apply_diag,productTerm,coeffApply]
  refine sum_congr rfl fun i _ => ?_
  rw [path_coeff,path_coeff]
  change (((B.compFormalMultilinearSeries (Arm.represent p)).comp v).coeff i)
    (((Arm.represent q).comp v).coeff (k-i)) = _
  rw [linear_coeff]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
