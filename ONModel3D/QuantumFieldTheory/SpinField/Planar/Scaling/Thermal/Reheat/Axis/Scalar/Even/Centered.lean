module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Mirror
import Mathlib.Tactic.Ring

/-! Subtracting the vacuum part of a reflected pair turns its
squared norm into the connected magnetic four-point reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Filter QFTInfra.Foundation
open Equator.Rigid (line)
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

def empty : Probe :=
  ⟨0,Fin.elim0,Fin.elim0,Rotation.positive_nil 0 _⟩

def pairProbe (Y : Config 2 2) (hY : Rotation.Positive 0 Y) : Probe :=
  ⟨2,fun _ => 0,Y,hY⟩

def centeredPair {Q : FieldLaw 2} (B : Reflection Q) (Y : Config 2 2) (hY : Rotation.Positive 0 Y) :
    B.Space :=
  B.vector (pairProbe Y hY) - (Equator.Magnetic.kernel Q 2 (fun _ => 0) Y : ℂ) • B.vector empty

private theorem kernel_nil (Q : FieldLaw 2) (l : Fin 0 → Fin 2) (x : Config 2 0) :
    Equator.Magnetic.kernel Q 0 l x = 1 := by
  classical
  have hi : Function.Injective x := fun i => i.elim0
  simp only [Equator.Magnetic.kernel, ite_eq_left hi]
  have he : (fun j => RealWord Q l (Rotation.probes x j)) = fun _ => 1 := by
    funext j
    simp [RealWord, mixedMoment]
  rw [he]
  exact (tendsto_const_nhds (x := (1:ℝ))).limUnder_eq

variable {S : LatticeFamily} {Q : FieldLaw 2}

private theorem pair_radial (hS : IsRawField S) (hQ : Q ∈ family S) {Y : Config 2 2}
    (hy : Y 0 ≠ Y 1) :
    Equator.Magnetic.kernel Q 2 (fun _ => 0) Y = line Q (radius (Y 0-Y 1)) := by
  have hlabel : (![0,0] : Fin 2 → Fin 2) = fun _ => 0 := by
    funext i
    fin_cases i <;> rfl
  have hpos : (![Y 0,Y 1] : Config 2 2) = Y := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg₂ (Equator.Magnetic.kernel Q 2) hlabel.symm hpos.symm).trans
    (Axis.radial hS hQ hy)

theorem twin_kernel (hS : IsRawField S) (hQ : Q ∈ family S) {Y : Config 2 2}
    (hY : Rotation.Positive 0 Y) :
    Equator.Magnetic.kernel Q 2 (fun _ => 0) (twin Y) =
      Equator.Magnetic.kernel Q 2 (fun _ => 0) Y := by
  have ho : (0 : Fin 2) ≠ 1 := by decide
  have hy : Y 0 ≠ Y 1 := fun he => ho (hY.2 (congrFun he 0))
  have ht : twin Y 0 ≠ twin Y 1 := fun he => hy ((coordinateFieldMirror 0).reflect.injective he)
  have hd := twin_within (Y := Y) (r := radius (Y 1-Y 0)) rfl 0 1 ho
  rw [pair_radial hS hQ ht,pair_radial hS hQ hy,hd.1,hd.2]

theorem centeredPair_norm_sq (hS : IsRawField S) (hQ : Q ∈ family S) (B : Reflection Q)
    (Y : Config 2 2) (hY : Rotation.Positive 0 Y) :
    ‖centeredPair B Y hY‖^2 =
      covariance (Equator.Magnetic.kernel Q) (fun _ => 0) (fun _ => 0) Y (twin Y) := by
  let p := pairProbe Y hY
  let a := Equator.Magnetic.kernel Q 2 (fun _ => 0) Y
  have hpp : ‖B.vector p‖^2 =
      Equator.Magnetic.kernel Q 4 (Fin.append (fun _ : Fin 2 => 0) (fun _ : Fin 2 => 0))
        (Fin.append (twin Y) Y) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),B.gram]
    rfl
  have h0 : ‖B.vector empty‖^2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),B.gram]
    have he : Equator.Magnetic.kernel Q (empty.n+empty.n) (Fin.append empty.label empty.label)
        (Rotation.mirrorPair 0 empty.position empty.position) = 1 :=
      kernel_nil Q _ _
    rw [he]
    rfl
  have hpe : ⟪B.vector p,B.vector empty⟫_ℂ = (a : ℂ) := by
    rw [B.gram]
    change (Equator.Magnetic.kernel Q 2 (Fin.append (fun _ : Fin 2 => 0) Fin.elim0)
      (Fin.append (twin Y) Fin.elim0) : ℂ) = (a : ℂ)
    rw [Fin.append_elim0,Fin.append_elim0]
    change (Equator.Magnetic.kernel Q 2 (fun _ => 0) (twin Y) : ℂ) = (a : ℂ)
    rw [twin_kernel hS hQ hY]
  change ‖B.vector p - (a : ℂ) • B.vector empty‖^2 = _
  rw [norm_sub_sq (𝕜 := ℂ),hpp,inner_smul_right,hpe,← Complex.ofReal_mul]
  change _ - 2 * (a*a) + ‖(a : ℂ) • B.vector empty‖^2 = _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,h0,mul_one,sq_abs]
  let c := Equator.Magnetic.kernel Q 4 (Fin.append (fun _ : Fin 2 => 0) (fun _ : Fin 2 => 0))
    (Fin.append (twin Y) Y)
  change c - 2 * (a*a) + a^2 = _
  calc
    _ = c - a*a := by ring
    _ = _ := congrArg (fun z => c - a*z) (twin_kernel hS hQ hY).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
end
