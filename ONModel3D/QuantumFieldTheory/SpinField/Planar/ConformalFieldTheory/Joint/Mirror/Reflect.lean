module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Symmetry

/-!
# Reflection of the lattice observables

The lattice is reflected in the plane through the midpoints of the bonds
from time zero to time one. Spins and local tensors move to the mirror
site. A time bond changes its orientation and moves by one more site.
Relative to the cell of the reflected point these displacements are
nonnegative and at most two.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror

open Critical NonGaussian Filter MeasureTheory Function
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress.Conservation (frame frame_time frame_diagonal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : LocalTensor}
  {z : Spacing → Spacing}

/-- The unit site in the time direction. -/
def ahead : Site := Pi.single 0 1

/-- Reflection of sites in the plane of time one half. -/
def mirror (x : Site) : Site := axisReflection 0 1 x

theorem mirror_apply (x : Site) (i : Fin 3) : mirror x i = if i = 0 then 1 - x 0 else x i := by
  unfold mirror axisReflection
  rcases eq_or_ne i 0 with rfl | h
  · rw [update_self, ite_eq_left rfl]
  · rw [update_of_ne h, ite_eq_right h]

/-- The spatial part and the time part of an observable. Only a current
has a time part. -/
def part : Bool → Label → Label
  | false, .inl (.inr (a, u)) => .inl (.inr (a, update u 0 0))
  | true, .inl (.inr (a, u)) => .inl (.inr (a, Pi.single 0 (u 0)))
  | false, .inl (.inl v) => .inl (.inl v)
  | true, .inl (.inl _) => .inl (.inl 0)
  | false, .inr A => .inr A
  | true, .inr _ => .inr 0

private theorem spin_zero (a : Spacing) (p : Site) (σ : SpinConfiguration 2) :
    observable z U a (.inl (.inl 0)) p σ = 0 := by
  change (z a).val * (∑ i, (0 : ℝ) * (σ p).val i) = 0
  simp

private theorem tensor_zero (a : Spacing) (p : Site) (σ : SpinConfiguration 2) :
    observable z U a (.inr 0) p σ = 0 := by
  change a.val⁻¹ ^ 3 * (∑ i, ∑ j, (0 : ℝ) * U (fun x => σ (p + x)) i j) = 0
  simp

private theorem current_apply (a : Spacing) (u : Point 2) (p : Site) (σ : SpinConfiguration 2) :
    observable z U a (.inl (.inr ((), u))) p σ = a.val⁻¹ ^ 2 *
      (u 0 * Current.bond betaChi 0 p σ + u 1 * Current.bond betaChi 1 p σ +
        u 2 * Current.bond betaChi 2 p σ) :=
  congrArg (a.val⁻¹ ^ 2 * ·) (Fin.sum_univ_three _)

/-- The two parts at one site add up to the observable. -/
theorem part_sum (a : Spacing) (l : Label) (p : Site) (σ : SpinConfiguration 2) :
    ∑ b, observable z U a (part b l) p σ = observable z U a l p σ := by
  rw [Fintype.sum_bool]
  rcases l with (v | ⟨⟨⟩, u⟩) | A
  · exact (congrArg (· + _) (spin_zero a p σ)).trans (zero_add _)
  · simp only [part, current_apply]
    simp
    ring
  · exact (congrArg (· + _) (tensor_zero a p σ)).trans (zero_add _)

private theorem bond_time (β : ℝ) (p : Site) (σ : SpinConfiguration 2) :
    Current.bond β 0 p (σ ∘ mirror) = -Current.bond β 0 (mirror p - ahead) σ := by
  have h : mirror (p + Pi.single 0 1) = mirror p - ahead := by
    funext i
    rw [mirror_apply, Pi.sub_apply, mirror_apply]
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [ite_eq_left, Pi.add_apply, ahead, Pi.single_eq_same]
      ring
    · simp only [ite_eq_right hi, Pi.add_apply, ahead, Pi.single_eq_of_ne hi]
      ring
  rw [Current.Assembly.bond_det, Current.Assembly.bond_det, comp_apply, comp_apply, h,
    show mirror p - ahead + Pi.single 0 1 = mirror p from sub_add_cancel _ _]
  ring

private theorem bond_space (β : ℝ) {i : Fin 3} (hi : i ≠ 0) (p : Site)
    (σ : SpinConfiguration 2) :
    Current.bond β i p (σ ∘ mirror) = Current.bond β i (mirror p) σ := by
  have h : mirror (p + Pi.single i 1) = mirror p + Pi.single i 1 := by
    funext j
    rw [mirror_apply, Pi.add_apply (mirror p), mirror_apply]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [ite_eq_left rfl, ite_eq_left rfl, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hi)]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj, Pi.add_apply]
  rw [Current.Assembly.bond_det, Current.Assembly.bond_det, comp_apply, comp_apply, h]

/-- The time reflection as an integer matrix. -/
private def flip : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal fun i => if i = 0 then -1 else 1

private theorem flip_orthogonal : flip.transpose * flip = 1 := by
  rw [flip, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

private theorem flip_frame : flip.map (Int.cast : ℤ → ℝ) = frame := by
  rw [frame_diagonal, flip, Matrix.diagonal_map Int.cast_zero]
  congr 1
  funext i
  fin_cases i <;> simp

theorem frame_apply (u : Point 2) (i : Fin 3) :
    frame.mulVec u i = (if i = 0 then -1 else 1) * u i := by
  rw [frame_diagonal, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

private theorem tensor_mirror (hU : IsLocalTensor ν U) (a : Spacing) (A : Frame 2) (p : Site)
    (σ : SpinConfiguration 2) : observable z U a (.inr A) p (σ ∘ mirror) =
      observable z U a (.inr (frame * A * frame.transpose)) (mirror p) σ := by
  let τ : SpinConfiguration 2 := fun x => σ (mirror p + x)
  have hs : (fun x => (σ ∘ mirror) (p + x)) = τ ∘ flip.transpose.mulVec := by
    funext x
    change σ (mirror (p + x)) = σ (mirror p + flip.transpose.mulVec x)
    congr 1
    funext i
    rw [flip, Matrix.diagonal_transpose, Pi.add_apply, Matrix.mulVec_diagonal, mirror_apply,
      mirror_apply]
    split_ifs with hi
    · subst hi
      rw [Pi.add_apply]
      ring
    · rw [Pi.add_apply, one_mul]
  have hc := hU.cubic flip flip_orthogonal τ
  dsimp only at hc
  rw [flip_frame] at hc
  change a.val⁻¹ ^ 3 * (∑ i, ∑ j, A i j * U (fun x => (σ ∘ mirror) (p + x)) i j) =
    a.val⁻¹ ^ 3 * ∑ i, ∑ j, (frame * A * frame.transpose) i j * U τ i j
  rw [hs, hc]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [frame_diagonal, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- An observable on the reflected configuration is the reflected
observable near the mirror site. -/
theorem observable_mirror (hU : IsLocalTensor ν U) (a : Spacing) (l : Label) (p : Site)
    (σ : SpinConfiguration 2) : observable z U a l p (σ ∘ mirror) =
      ∑ b, observable z U a (part b (CurrentStressKernel.transform frame l))
        (mirror p - if b then ahead else 0) σ := by
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, sub_zero]
  rcases l with (v | ⟨⟨⟩, u⟩) | A
  · exact ((congrArg (· + _) (spin_zero a _ σ)).trans (zero_add _)).symm
  · have ht : CurrentStressKernel.transform frame (.inl (.inr ((), u)) : Label) =
        .inl (.inr ((), fun i => (if i = 0 then -1 else 1) * u i)) :=
      congrArg (fun v : Point 2 => (.inl (.inr ((), v)) : Label)) (funext (frame_apply u))
    rw [ht]
    simp only [part, current_apply, bond_time,
      bond_space betaChi (show (1 : Fin 3) ≠ 0 by decide),
      bond_space betaChi (show (2 : Fin 3) ≠ 0 by decide)]
    simp
    ring
  · exact (tensor_mirror hU a A p σ).trans
      ((congrArg (· + _) (tensor_zero a _ σ)).trans (zero_add _)).symm

/-- Displacement from the cell of the reflected point. -/
def offset (a : Spacing) (x : Point 2) (b : Bool) : Site :=
  mirror (Scaling.Collision.cell a x) - (if b then ahead else 0) -
    Scaling.Collision.cell a (frame.mulVec x)

theorem offset_bounds (a : Spacing) (x : Point 2) (b : Bool) (i : Fin 3) :
    0 ≤ offset a x b i ∧ offset a x b i ≤ 2 := by
  have hb : (if b then ahead else 0 : Site) i = if i = 0 then (if b then 1 else 0) else 0 := by
    cases b <;> by_cases hi : i = 0 <;> simp [ahead, hi]
  unfold offset
  rw [Pi.sub_apply, Pi.sub_apply, mirror_apply, hb]
  simp only [Scaling.Collision.cell, frame_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · have h₁ := Int.floor_le_ceil (x 0 / a.val)
    have h₂ := Int.ceil_le_floor_add_one (x 0 / a.val)
    simp only [ite_true, neg_mul, one_mul, neg_div, Int.floor_neg]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      omega
    · simp only [ite_true]
      omega
  · simp only [ite_eq_right hi, one_mul]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
end
