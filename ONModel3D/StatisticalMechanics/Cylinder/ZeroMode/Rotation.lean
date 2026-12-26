module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Fourier
import Mathlib.Tactic

/-! The transverse block of a stabilizing rotation acts orthogonally on the constant mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

def rotate (g : H N) (z : Field N) : Field N := Mehler.transverse g *ᵥ z

theorem transverse_inv (g : H N) : Mehler.transverse g⁻¹ = (Mehler.transverse g)ᵀ := rfl

theorem transverse_one (N : ℕ+) : Mehler.transverse (1 : H N) = 1 := by
  ext i j
  change (1 : Matrix (Fin N) (Fin N) ℝ) i j = _
  simp [Matrix.one_apply, Subtype.val_inj]

theorem transverse_mul (g h : H N) :
    Mehler.transverse (g * h) = Mehler.transverse g * Mehler.transverse h := by
  let _ : Unique {i : Fin N // ¬0 < i} :=
    ⟨⟨⟨0, lt_irrefl _⟩⟩, fun i => Subtype.ext (le_antisymm (le_of_not_gt i.property)
      (Fin.zero_le _))⟩
  ext i j
  change (g.val.val * h.val.val) i j = _
  rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < i),
    Fintype.sum_unique (ι := {i : Fin N // ¬0 < i})]
  change _ + g.val.val i 0 * h.val.val 0 j = _
  rw [col_zero, ite_eq_right i.property.ne', zero_mul, add_zero]
  rfl

theorem rotate_one (z : Field N) : rotate 1 z = z := by
  rw [rotate, transverse_one, Matrix.one_mulVec]

theorem rotate_mul (g h : H N) (z : Field N) : rotate (g * h) z = rotate g (rotate h z) := by
  rw [rotate, transverse_mul, ← Matrix.mulVec_mulVec]
  rfl

theorem rotate_inv (g : H N) (z : Field N) : rotate g⁻¹ (rotate g z) = z := by
  rw [← rotate_mul, inv_mul_cancel, rotate_one]

theorem rotate_rotate_inv (g : H N) (z : Field N) : rotate g (rotate g⁻¹ z) = z := by
  rw [← rotate_mul, mul_inv_cancel, rotate_one]

theorem rotate_add (g : H N) (x z : Field N) : rotate g (x + z) = rotate g x + rotate g z :=
  Matrix.mulVec_add _ _ _

theorem rotate_sub (g : H N) (x z : Field N) : rotate g (x - z) = rotate g x - rotate g z :=
  Matrix.mulVec_sub _ _ _

theorem rotate_dot (g : H N) (x z : Field N) : rotate g x ⬝ᵥ rotate g z = x ⬝ᵥ z :=
  Mehler.dot_preserved (Mehler.transverse_orthogonal g) x z

theorem rotate_sq (g : H N) (x : Field N) : ∑ i, rotate g x i ^ 2 = ∑ i, x i ^ 2 := by
  simp only [sq]
  exact rotate_dot g x x

theorem continuous_rotate (g : H N) : Continuous (rotate g) :=
  (Mehler.transverse g).toLin'.continuous_of_finiteDimensional

theorem det_abs (g : H N) : |(Mehler.transverse g).det| = 1 := by
  have h := congrArg Matrix.det (Mehler.transverse_orthogonal g)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  rcases sq_eq_one_iff.mp h with he | he <;> simp [he]

theorem rotate_preserving (g : H N) : MeasurePreserving (rotate g) volume volume := by
  have hd : LinearMap.det (Mehler.transverse g).toLin' ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact (abs_pos.mp ((det_abs g).symm ▸ zero_lt_one))
  refine ⟨(continuous_rotate g).measurable, ?_⟩
  change volume.map (Mehler.transverse g).toLin' = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd, LinearMap.det_toLin',
    abs_inv, det_abs, inv_one, ENNReal.ofReal_one, one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
