module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Joint.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Conjugate

/-! # Reverse and conjugate local readings -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular.Mark

open Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

private theorem norm_map_conj {I : Type*} [Fintype I] [DecidableEq I] (Z : Matrix I I ℂ) :
    ‖Z.map conj‖ = ‖Z‖ := by
  let e := Equiv.refl I
  have h : Recovery.Plane.Sheet.Mirror.Support.conjugateMatrix e Z = Z.map conj := by
    ext i j
    rfl
  rw [← h]
  exact Recovery.Plane.Sheet.Mirror.Support.norm_conjugateMatrix e Z

private theorem transpose_eq {I : Type*} (Z : Matrix I I ℂ) :
    Zᵀ = (Z.map conj)ᴴ := by
  ext i j
  exact (star_star _).symm

private theorem norm_transpose {I : Type*} [Fintype I] [DecidableEq I] (Z : Matrix I I ℂ) :
    ‖Zᵀ‖ = ‖Z‖ := by
  rw [transpose_eq, Matrix.l2_opNorm_conjTranspose, norm_map_conj]

variable {n : ℕ} {b d : ℕ+}

private theorem layer_map_conj : (Flat.layer n b d).map conj = Flat.layer n b d := by
  ext u v
  simp [Flat.layer, Kernel.complexTransfer]

private theorem layer_transpose : (Flat.layer n b d)ᵀ = Flat.layer n b d := by
  rw [transpose_eq, layer_map_conj]
  exact (Flat.layer_pos n b d).isHermitian.eq

/-- Reverse the order of the two layers in a reading. -/
def reverse (M : Mark n b d) : Mark n b d where
  support := M.support
  read := fun u v => M.read v u
  X := M.Yᵀ
  Y := M.Xᵀ
  norm_X := by rw [norm_transpose]; exact M.norm_Y
  norm_Y := by rw [norm_transpose]; exact M.norm_X
  X_off h i hi := (M.Y_off h i hi).symm
  Y_off h i hi := (M.X_off h i hi).symm
  read_local hu hv := M.read_local hv hu
  factor u v := by
    have h : Flat.layer n b d u v = Flat.layer n b d v u :=
      (congrArg (fun Z : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ => Z u v)
        (layer_transpose (n := n) (b := b) (d := d))).symm
    have ht : (M.X * Flat.layer n b d * M.Y : Matrix _ _ ℂ)ᵀ =
        M.Yᵀ * Flat.layer n b d * M.Xᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, layer_transpose, Matrix.mul_assoc]
    calc
      _ = Flat.layer n b d v u * M.read v u := by rw [h]
      _ = (M.X * Flat.layer n b d * M.Y : Matrix _ _ ℂ)ᵀ u v := M.factor v u
      _ = _ := by rw [ht]

/-- Conjugate all values of a reading. -/
def «conj» (M : Mark n b d) : Mark n b d where
  support := M.support
  read := fun u v => (starRingEnd ℂ) (M.read u v)
  X := M.X.map (starRingEnd ℂ)
  Y := M.Y.map (starRingEnd ℂ)
  norm_X := by rw [norm_map_conj]; exact M.norm_X
  norm_Y := by rw [norm_map_conj]; exact M.norm_Y
  X_off h i hi := M.X_off (fun hz => h (by simp [Matrix.map_apply, hz])) i hi
  Y_off h i hi := M.Y_off (fun hz => h (by simp [Matrix.map_apply, hz])) i hi
  read_local hu hv := congrArg (starRingEnd ℂ) (M.read_local hu hv)
  factor u v := by
    have hk : (starRingEnd ℂ) (Flat.layer n b d u v) = Flat.layer n b d u v :=
      congrArg (fun Z : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ => Z u v)
        (layer_map_conj (n := n) (b := b) (d := d))
    have hc := congrArg (starRingEnd ℂ) (M.factor u v)
    rw [map_mul, hk] at hc
    have hm : (M.X * Flat.layer n b d * M.Y : Matrix _ _ ℂ).map (starRingEnd ℂ) =
        M.X.map (starRingEnd ℂ) * Flat.layer n b d * M.Y.map (starRingEnd ℂ) := by
      rw [Matrix.map_mul, Matrix.map_mul, layer_map_conj]
    exact hc.trans (congrArg
      (fun Z : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ => Z u v) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular.Mark
end
