module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Align
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Nonnegative reference integrals

If the integral of a monomial is nonzero, preservation of the
independent spin measure forces all its transformation factors to be
one. The monomial can then be evaluated after alignment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open StatisticalMechanics StatisticalMechanics.PhaseDiagram

namespace Switch

variable (g : Switch)

def perm (n : ℕ) : Equiv.Perm ↥(box n) where
  toFun i := ⟨g.image i.val, g.image_mem.mpr i.property⟩
  invFun i := ⟨g.image i.val, g.image_mem.mpr i.property⟩
  left_inv i := Subtype.ext (g.image_image i.val)
  right_inv i := Subtype.ext (g.image_image i.val)

def pattern (n : ℕ) (η : Pattern 2 (box n)) : Pattern 2 (box n) :=
  fun i => rotateSpin (g.action i.val) (η (g.perm n i))

private theorem perm_preserving {ι : Type} [Fintype ι] (p : Equiv.Perm ι) :
    MeasurePreserving (fun η : ι → Spin 2 => η ∘ p) (Measure.pi (fun _ => sphereLaw 2))
      (Measure.pi (fun _ => sphereLaw 2)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => Spin 2) p.symm
  have he (η : ι → Spin 2) (i : ι) : e η i = η (p i) := by
    simpa only [Equiv.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spin 2) p.symm η (p i)
  rw [show (fun η : ι → Spin 2 => η ∘ p) = e from funext fun η => (funext (he η)).symm]
  exact measurePreserving_piCongrLeft (fun _ => sphereLaw 2) p.symm

theorem preserving (n : ℕ) :
    MeasurePreserving (g.pattern n) (reference 2 (box n)) (reference 2 (box n)) := by
  let F (η : Pattern 2 (box n)) := fun i : ↥(box n) => rotateSpin (g.action i.val) (η i)
  have hf : MeasurePreserving F (reference 2 (box n)) (reference 2 (box n)) :=
    measurePreserving_pi (fun _ : ↥(box n) => sphereLaw 2) (fun _ => sphereLaw 2)
      (f := fun i => rotateSpin (g.action i.val)) fun _ => rotateSpin_measurePreserving _
  exact hf.comp (perm_preserving (g.perm n))

theorem fill_pattern (η : Pattern 2 (box n)) :
    fill n (g.pattern n η) = g.stage n (fill n η) := by
  funext x
  by_cases hx : x ∈ box n
  · rw [stage, ite_eq_left hx, apply, fill, fillRegion, fillRegion,
      dite_eq_left hx, dite_eq_left (g.image_mem.mpr hx)]
    rfl
  · simp [stage, fill, fillRegion, hx]

theorem integral_stage (hX : Continuous X) (n : ℕ) :
    (∫ η, X (g.stage n (fill n η)) ∂reference 2 (box n)) =
      ∫ η, X (fill n η) ∂reference 2 (box n) := by
  have he := g.preserving n
  have hf : Continuous (fun η => X (fill n η)) := hX.comp (continuous_fill _ _)
  simp_rw [← g.fill_pattern]
  rw [← integral_map he.aemeasurable hf.aestronglyMeasurable, he.map_eq]

end Switch

theorem Monomial.nonneg (h : Monomial X) (n : ℕ) :
    0 ≤ ∫ η, X (fill n η) ∂reference 2 (box n) := by
  by_cases hm : (∫ η, X (fill n η) ∂reference 2 (box n)) = 0
  · exact hm.ge
  refine integral_nonneg fun η => ?_
  let g := align (fill n η)
  obtain ⟨a, ha⟩ := h.stage g n
  have he := g.integral_stage h.continuous n
  simp_rw [ha, integral_const_mul] at he
  have ha' : a = 1 := (mul_right_cancel₀ hm) (he.trans (one_mul _).symm)
  have hp := h.aligned η
  rw [ha, ha', one_mul] at hp
  exact hp

theorem Positive.nonneg (h : Positive X) (n : ℕ) :
    0 ≤ ∫ η, X (fill n η) ∂reference 2 (box n) := by
  have hi {Y : Observable} (hy : Positive Y) :
      Integrable (fun η => Y (fill n η)) (reference 2 (box n)) :=
    (hy.continuous.comp (continuous_fill _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  induction h with
  | basic h => exact h.nonneg n
  | smul ha _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact mul_nonneg ha ih
  | add hf hg ih il =>
    simp only [Pi.add_apply, integral_add (hi hf) (hi hg)]
    exact add_nonneg ih il

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
