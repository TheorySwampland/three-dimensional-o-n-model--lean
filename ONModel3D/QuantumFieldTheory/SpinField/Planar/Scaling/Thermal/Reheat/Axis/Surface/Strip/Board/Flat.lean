module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Chain
import Mathlib.Tactic.Ring

/-! The flat angular Gram chain has the same traces and norm as the thermal transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance.Heat.Board
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance.Heat.Board.Space (chain chain_posSemidef)

def flatWeight (n : ℕ) (T d : ℕ+) (x : Flat.Layer n T d) : ℝ :=
  (Fintype.card (Flat.Layer n T d) : ℝ)⁻¹ *
    Kernel.half (β : ℝ) (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) x ^ 2

def flat (n : ℕ) (T d : ℕ+) : Matrix (Flat.Layer n T d) (Flat.Layer n T d) ℝ :=
  chain (Strip.Board.Layer.legs β n) (flatWeight β n T d)

def gram (n : ℕ) (T d : ℕ+) : Matrix (Flat.Layer n T d) (Flat.Layer n T d) ℝ :=
  Matrix.of fun i x =>
    Strip.Board.Layer.legs β n x i * Kernel.half (β : ℝ) (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) x /
      Real.sqrt (Fintype.card (Flat.Layer n T d))

theorem gram_mul_transpose (n : ℕ) (T d : ℕ+) :
    gram β n T d * (gram β n T d)ᵀ = flat β n T d := by
  ext i j
  simp only [flat, chain, gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [flatWeight, div_mul_div_comm, ← pow_two (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _),
    div_eq_mul_inv]
  ring

private theorem transfer_apply {X : Type} [Fintype X] (n : ℕ) (f g : X → X)
    (x z : X → Angular.Bits n) (A : Fintype (X → Angular.Bits n)) :
    Strip.Board.transfer β n f g x z = ((@Fintype.card _ A : ℕ) : ℝ)⁻¹ *
      (Kernel.half (β : ℝ) (Angular.canonical n) f g x *
        Kernel.vertical (β : ℝ) (Angular.canonical n) x z *
        Kernel.half (β : ℝ) (Angular.canonical n) f g z) := by
  unfold Strip.Board.transfer Kernel.transfer
  have hcard (B : Fintype (X → Angular.Bits n)) : @Fintype.card _ B = @Fintype.card _ A :=
    @Fintype.card_congr _ _ B A (Equiv.refl _)
  simp only [hcard]

theorem transpose_gram_mul (n : ℕ) (T d : ℕ+) :
    (gram β n T d)ᵀ * gram β n T d =
      Strip.Board.transfer (X := Strip.Flat.Section T d) β n (· + (1, 0)) (· + (0, 1)) := by
  ext x z
  have hV : (∑ y : Flat.Layer n T d, Strip.Board.Layer.legs β n x y * Strip.Board.Layer.legs β n z y) =
      Kernel.vertical (β : ℝ) (Angular.canonical n) x z := by
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (Strip.Board.Layer.legs_eq β n x z)
    ext y
    simp only [Finset.mem_univ]
  refine Eq.trans ?_ (transfer_apply β n _ _ x z (inferInstance : Fintype (Flat.Layer n T d))).symm
  change (∑ y, gram β n T d y x * gram β n T d y z) =
    (Fintype.card (Flat.Layer n T d) : ℝ)⁻¹ *
      (Kernel.half (β : ℝ) (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) x *
        Kernel.vertical (β : ℝ) (Angular.canonical n) x z *
        Kernel.half (β : ℝ) (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) z)
  rw [← hV]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [gram, Matrix.of_apply]
  rw [div_mul_div_comm, ← pow_two (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]
  ring

theorem gram_complex (n : ℕ) (T d : ℕ+) :
    ((gram β n T d).map Complex.ofReal)ᴴ * (gram β n T d).map Complex.ofReal = Strip.Flat.layer β n T d := by
  have he : (gram β n T d)ᵀ.map Complex.ofRealHom = ((gram β n T d).map Complex.ofRealHom)ᴴ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal]
  change ((gram β n T d).map Complex.ofRealHom)ᴴ * (gram β n T d).map Complex.ofRealHom =
    (Strip.Board.transfer (X := Strip.Flat.Section T d) β n (· + (1, 0)) (· + (0, 1))).map Complex.ofRealHom
  rw [← he, ← Matrix.map_mul, transpose_gram_mul]

theorem flat_data (n : ℕ) (T d : ℕ+) :
    (flat β n T d).PosSemidef ∧ ‖flat β n T d‖ = ‖Strip.Flat.layer β n T d‖ ∧
      ∀ m : ℕ+, ((flat β n T d) ^ m.val).trace = Strip.Flat.Z β n m T d := by
  have hp : (flat β n T d).PosSemidef := chain_posSemidef _ _ fun x =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  have hn := (Layer.norm_swap (gram β n T d)).symm
  rw [gram_mul_transpose, transpose_gram_mul] at hn
  refine ⟨hp, hn.trans (Strip.Board.transfer_norm β n _ _), fun m => ?_⟩
  have ht := Matrix.trace_mul_pow_comm_of_ne_zero (gram β n T d) (gram β n T d)ᵀ m.pos.ne'
  rw [gram_mul_transpose, transpose_gram_mul, Strip.Board.transfer_trace β _ m _ _] at ht
  exact ht.trans (Strip.Flat.trace_re β n m T d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space
end
