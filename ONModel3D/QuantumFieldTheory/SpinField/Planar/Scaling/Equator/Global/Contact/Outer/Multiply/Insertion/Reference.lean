module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Insertion

/-! The insertion and its reference are self-adjoint in the actual
finite-region coordinates. The reference is a contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory Matrix UniqueCFT.Entropy
open Plane (block)
open Plane.Bridge (Config)
open Entry (head Head Rim)
open scoped Matrix.Norms.L2Operator

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (ν : ProbabilityMeasure Config) {A P : Finset Sweep.Site}

theorem kernel_head_nonneg (k : ℕ) (u : Rim A P k) (x : Pattern (block k A)) :
    0 ≤ Clamp.kernel ν.toMeasure (head A P k) u x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem kernel_head_total (k : ℕ) (u : Rim A P k) :
    (∑ x, Clamp.kernel ν.toMeasure (head A P k) u x) ≤ 1 := by
  rw [← Clamp.kernel_eq ν.toMeasure (Entry.measurable_head A P k)
    (measurable_const (a := ()))]
  exact Clamp.conditional_total _ u

def referenceAt (ha : A ⊆ P) (k : ℕ) :
    Matrix (Pattern (block k P)) (Pattern (block k P)) ℂ :=
  let e := (Mutual.subsetSplit (Plane.block_mono (le_refl k) ha)).symm
  Matrix.reindex e e (controlledReference (Clamp.kernel ν.toMeasure (head A P k)))

theorem referenceAt_norm (ha : A ⊆ P) (k : ℕ) : ‖referenceAt ν ha k‖ ≤ 1 := by
  unfold referenceAt
  rw [norm_reindex]
  exact controlledReference_norm_le_one
    (kernel_head_nonneg ν k) (kernel_head_total ν k)

theorem referenceAt_star (ha : A ⊆ P) (k : ℕ) :
    star (referenceAt ν ha k) = referenceAt ν ha k := by
  let m := Clamp.kernel ν.toMeasure (head A P k)
  let e := (Mutual.subsetSplit (Plane.block_mono (le_refl k) ha)).symm
  have h (u : Rim A P k) :
      star ((Clamp.reference (m u)).map Complex.ofReal) = (Clamp.reference (m u)).map Complex.ofReal := by
    ext x y
    simp only [Matrix.star_apply,Matrix.map_apply,Complex.star_def,Complex.conj_ofReal,
      Clamp.reference,Matrix.of_apply]
    exact congrArg Complex.ofReal (mul_comm _ _)
  have hc : star (controlledReference m) = controlledReference m := by
    change star (controlled (fun u => (Clamp.reference (m u)).map Complex.ofReal)) = _
    rw [← controlled_star]
    simp only [h,controlledReference]
  change (Matrix.reindex e e (controlledReference m))ᴴ = _
  rw [conjTranspose_reindex]
  change Matrix.reindex e e (star (controlledReference m)) = _
  rw [hc]
  rfl

theorem insertion_star {I : Type} [Fintype I] [DecidableEq I]
    (ha : A ⊆ P) (k : ℕ) (a : Head A P k → I) (r : ℝ) :
    star (insertion ν ha k a r) = insertion ν ha k a r := by
  let m := Clamp.kernel ν.toMeasure (head A P k)
  let e := (Mutual.subsetSplit (Plane.block_mono (le_refl k) ha)).symm
  have h (u : Rim A P k) :
      star ((Clamp.clamp (m u) (fun x => a (x,u)) r).map Complex.ofReal) =
        (Clamp.clamp (m u) (fun x => a (x,u)) r).map Complex.ofReal := by
    ext x y
    have ht := congrArg (fun M : Matrix (Pattern (block k A)) (Pattern (block k A)) ℝ => M x y)
      (Clamp.clamp_transpose (m u) (fun x => a (x,u)) r)
    simpa only [Matrix.star_apply,Matrix.map_apply,Complex.star_def,Complex.conj_ofReal,
      Matrix.transpose_apply] using congrArg Complex.ofReal ht
  have hc : star (controlledClamp m a r) = controlledClamp m a r := by
    change star (controlled (fun u => (Clamp.clamp (m u) (fun x => a (x,u)) r).map Complex.ofReal)) = _
    rw [← controlled_star]
    simp only [h,controlledClamp]
  change (Matrix.reindex e e (controlledClamp m a r))ᴴ = _
  rw [conjTranspose_reindex]
  change Matrix.reindex e e (star (controlledClamp m a r)) = _
  rw [hc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
