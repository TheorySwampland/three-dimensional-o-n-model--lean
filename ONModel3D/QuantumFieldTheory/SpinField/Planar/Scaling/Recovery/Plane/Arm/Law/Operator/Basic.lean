module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint

/-! Real diagonal operators on full finite layers. Their amplitudes
may depend on the spatial cutoff and the number of angle bits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law

open Critical (Spacing)
open Filter Matrix
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open scoped Matrix.Norms.L2Operator

abbrev FunctionSpace := ∀ p : Index, Words p → ℝ

variable (V : Ultrafilter Index) (f g : FunctionSpace)
  (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1)

def row (p : Index) : Wave.Layer p →L[ℂ] Wave.Layer p :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Words p)
    (Matrix.diagonal fun w => (f p w : ℂ))

theorem row_apply (p : Index) (v : Wave.Layer p) (w : Words p) :
    (row f p v).ofLp w = (f p w : ℂ) * v w := by
  rw [row, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

include hf in
theorem norm_row (p : Index) : ‖row f p‖ ≤ 1 := by
  rw [row, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hf p w

def seq : Ultra.operators Wave.Layer := ⟨row f, 1, norm_row f hf⟩

def op := Ultra.operator V (seq f hf)

theorem norm_op : ‖op V f hf‖ ≤ 1 :=
  Ultra.norm_operator V zero_le_one (.of_forall (norm_row f hf))

theorem op_self : IsSelfAdjoint (op V f hf) := by
  refine (Ultra.operator_adjoint (A := seq f hf) (B := seq f hf) V ?_).symm
  refine .of_forall fun p => ?_
  change row f p = star (row f p)
  simp only [row, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 2
  funext i
  simp

include hf hg in
theorem product_bound (p : Index) (w : Words p) : |f p w * g p w| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg p w)).trans (hf p w)

theorem op_mul : op V f hf * op V g hg =
    op V (fun p w => f p w * g p w) (product_bound f g hf hg) := by
  symm
  apply Ultra.operator_mul
  refine .of_forall fun p => ?_
  change row (fun p w => f p w * g p w) p = row f p * row g p
  simp only [row, ← map_mul, diagonal_mul_diagonal, Complex.ofReal_mul]

theorem op_commute : Commute (op V f hf) (op V g hg) := by
  change op V f hf * op V g hg = _
  rw [op_mul]
  apply Ultra.operator_mul
  refine .of_forall fun p => ?_
  change row (fun p w => f p w * g p w) p = row g p * row f p
  simp only [row, ← map_mul, diagonal_mul_diagonal, Complex.ofReal_mul, mul_comm]

theorem op_read (b : ℕ → Reading) : Commute (op V f hf) (Magnetic.op V b) :=
  op_commute V f (fun p => (b p.1).wave p) hf
    (fun p w => (b p.1).abs_wave_le_one p w)

def Outside (V : Ultrafilter Index) (a : ℕ → Spacing) (Y : Set ℂ)
    (f : FunctionSpace) : Prop :=
  ∀ᶠ p in V, ∀ x y : Words p, Wave.rest (bits a Y p) x = Wave.rest (bits a Y p) y →
    f p x = f p y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law
end
