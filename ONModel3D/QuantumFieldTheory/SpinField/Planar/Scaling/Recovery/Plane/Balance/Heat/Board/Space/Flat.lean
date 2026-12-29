module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer
import Mathlib.Tactic.Ring

/-! Opening the vertical bonds of the flat angular transfer gives a
Gram chain with the same norm and positive-power partition traces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Matrix.Norms.L2Operator

def flatWeight (n : ℕ) (T d : ℕ+) (x : Flat.Layer n T d) : ℝ :=
  (Fintype.card (Flat.Layer n T d) : ℝ)⁻¹ *
    Kernel.half betaChi (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) x ^ 2

def flat (n : ℕ) (T d : ℕ+) : Matrix (Flat.Layer n T d) (Flat.Layer n T d) ℝ :=
  chain (Layer.legs n) (flatWeight n T d)

def gram (n : ℕ) (T d : ℕ+) : Matrix (Flat.Layer n T d) (Flat.Layer n T d) ℝ :=
  Matrix.of fun i x =>
    Layer.legs n x i * Kernel.half betaChi (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) x /
      Real.sqrt (Fintype.card (Flat.Layer n T d))

theorem gram_mul_transpose (n : ℕ) (T d : ℕ+) :
    gram n T d * (gram n T d)ᵀ = flat n T d := by
  ext i j
  simp only [flat, chain, gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [flatWeight, div_mul_div_comm, ← pow_two (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _),
    div_eq_mul_inv]
  ring

private theorem transfer_apply {X : Type} [Fintype X] (n : ℕ) (f g : X → X)
    (x z : X → Angular.Bits n) (A : Fintype (X → Angular.Bits n)) :
    Board.transfer n f g x z = ((@Fintype.card _ A : ℕ) : ℝ)⁻¹ *
      (Kernel.half betaChi (Angular.canonical n) f g x *
        Kernel.vertical betaChi (Angular.canonical n) x z *
        Kernel.half betaChi (Angular.canonical n) f g z) := by
  unfold Board.transfer Kernel.transfer
  have hcard (B : Fintype (X → Angular.Bits n)) : @Fintype.card _ B = @Fintype.card _ A :=
    @Fintype.card_congr _ _ B A (Equiv.refl _)
  simp only [hcard]

theorem transpose_gram_mul (n : ℕ) (T d : ℕ+) :
    (gram n T d)ᵀ * gram n T d =
      Board.transfer (X := Flat.Section T d) n (· + (1, 0)) (· + (0, 1)) := by
  ext x z
  have hV : (∑ y : Flat.Layer n T d, Layer.legs n x y * Layer.legs n z y) =
      Kernel.vertical betaChi (Angular.canonical n) x z := by
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (Layer.legs_eq n x z)
    ext y
    simp only [Finset.mem_univ]
  refine Eq.trans ?_ (transfer_apply n _ _ x z (inferInstance : Fintype (Flat.Layer n T d))).symm
  change (∑ y, gram n T d y x * gram n T d y z) =
    (Fintype.card (Flat.Layer n T d) : ℝ)⁻¹ *
      (Kernel.half betaChi (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) x *
        Kernel.vertical betaChi (Angular.canonical n) x z *
        Kernel.half betaChi (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) z)
  rw [← hV]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [gram, Matrix.of_apply]
  rw [div_mul_div_comm, ← pow_two (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]
  ring

theorem gram_complex (n : ℕ) (T d : ℕ+) :
    ((gram n T d).map Complex.ofReal)ᴴ * (gram n T d).map Complex.ofReal = Flat.layer n T d := by
  have he : (gram n T d)ᵀ.map Complex.ofRealHom = ((gram n T d).map Complex.ofRealHom)ᴴ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal]
  change ((gram n T d).map Complex.ofRealHom)ᴴ * (gram n T d).map Complex.ofRealHom =
    (Board.transfer (X := Flat.Section T d) n (· + (1, 0)) (· + (0, 1))).map Complex.ofRealHom
  rw [← he, ← Matrix.map_mul, transpose_gram_mul]

theorem flat_data (n : ℕ) (T d : ℕ+) :
    (flat n T d).PosSemidef ∧ ‖flat n T d‖ = ‖Flat.layer n T d‖ ∧
      ∀ m : ℕ+, ((flat n T d) ^ m.val).trace = Flat.Z n m T d := by
  have hp : (flat n T d).PosSemidef := chain_posSemidef _ _ fun x =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  have hn := (Layer.norm_swap (gram n T d)).symm
  rw [gram_mul_transpose, transpose_gram_mul] at hn
  refine ⟨hp, hn.trans (Board.transfer_norm n _ _), fun m => ?_⟩
  have ht := Matrix.trace_mul_pow_comm_of_ne_zero (gram n T d) (gram n T d)ᵀ m.pos.ne'
  rw [gram_mul_transpose, transpose_gram_mul, Board.transfer_trace _ m _ _] at ht
  exact ht.trans (Flat.trace_re n m T d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
