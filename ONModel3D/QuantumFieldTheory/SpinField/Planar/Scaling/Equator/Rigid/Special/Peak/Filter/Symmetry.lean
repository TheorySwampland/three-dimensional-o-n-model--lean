module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Vector

/-! The gradient of an invariant lattice scalar is a polar vector.
The transformation of its central differences follows from that of a
diagonal tensor with all diagonal entries equal. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical NonGaussian MeasureTheory
open Stress (direction Tensor)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X Y : Observable} {V W : Fin 3 → Observable}

theorem Scalar.zero : Scalar 0 := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Scalar.smul (h : Scalar X) (c : ℝ) : Scalar (c • X) :=
  ⟨fun O σ τ he => congrArg (c • ·) (h.invariant O σ τ he),
    fun σ π a => congrArg (c • ·) (h.cubic σ π a)⟩

theorem Scalar.sub (h : Scalar X) (k : Scalar Y) : Scalar (X-Y) :=
  ⟨fun O σ τ he => congrArg₂ (· - ·) (h.invariant O σ τ he) (k.invariant O σ τ he),
    fun σ π a => congrArg₂ (· - ·) (h.cubic σ π a) (k.cubic σ π a)⟩

theorem Scalar.add (h : Scalar X) (k : Scalar Y) : Scalar (X+Y) := by
  simpa only [neg_one_smul, sub_neg_eq_add] using h.sub (k.smul (-1))

theorem Polar.smul (h : Polar V) (c : ℝ) : Polar (c • V) := by
  refine ⟨fun i O σ τ he => congrArg (c • ·) (h.invariant i O σ τ he), ?_⟩
  intro σ π a i
  simp only [Pi.smul_apply, smul_eq_mul, h.cubic, mul_left_comm c]

theorem Polar.sub (h : Polar V) (k : Polar W) : Polar (V-W) := by
  refine ⟨fun i O σ τ he => congrArg₂ (· - ·) (h.invariant i O σ τ he) (k.invariant i O σ τ he),
    ?_⟩
  intro σ π a i
  simp only [Pi.sub_apply, h.cubic, k.cubic, mul_sub]

theorem Polar.add (h : Polar V) (k : Polar W) : Polar (V+W) := by
  simpa only [neg_one_smul, sub_neg_eq_add] using h.sub (k.smul (-1))

theorem Polar.odd (h : Polar V) (i : Fin 3) (σ : SpinConfiguration 2) :
    V i (σ ∘ Neg.neg) = -V i σ := by
  have he : signedPermutation (Equiv.refl _) (direction ∘ fun _ => false) = Neg.neg := by
    funext x j
    simp [signedPermutation, direction]
  simpa only [Equiv.refl_apply, he, show direction false = -1 from rfl,
    Int.cast_neg, Int.cast_one, neg_one_mul] using h.cubic σ (Equiv.refl _) (fun _ => false) i

private theorem Scalar.tensor (h : Scalar X) :
    CubicTensor (fun σ => Matrix.diagonal (fun _ => X σ) : SpinConfiguration 2 → Tensor) := by
  intro σ π a i j
  dsimp only
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, h.cubic]
    cases a (π.symm i) <;> norm_num [direction]
  rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (π.symm.injective.ne hij),
    mul_zero]

theorem Scalar.grad (h : Scalar X) (s : ℝ) : Polar (WallFilter.grad s X) := by
  refine Polar.smul (V := fun i => Displacement.central i X) ⟨?_, ?_⟩ s
  · intro i O σ τ he
    have ht (u : Site) : X (QFTInfra.LatticeMaximalCorrelation.translate u τ) = X (QFTInfra.LatticeMaximalCorrelation.translate u σ) :=
      h.invariant O _ _ fun x => he (u+x)
    simp only [Displacement.central, Pi.smul_apply, Pi.sub_apply, shift, Function.comp_apply, ht]
  intro σ π a i
  simpa only [Matrix.diagonal_apply_eq] using Grid.central_cubic h.tensor σ π a i i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
