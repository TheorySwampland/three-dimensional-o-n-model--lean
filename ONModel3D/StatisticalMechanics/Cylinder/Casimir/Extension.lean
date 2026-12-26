module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Plane
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! A tensor embedding gives each orbit map a polynomial extension
to all real matrices. Its differential is used only along paths in
the orthogonal group through the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

abbrev Mat (N : ℕ+) := Matrix (Fin N) (Fin N) ℝ

def Regular (R : Action N d) : Prop :=
  ∀ v : Carrier d, ∃ f : Mat N → Carrier d,
    Differentiable ℝ f ∧ ∀ g : GroupO N, f g.val = R g v

variable {J : Type} [Fintype J] [DecidableEq J]

def extension (x : Tensor N J) (A : Mat N) : Tensor N J :=
  fun i => ∑ j : J → Fin N, (∏ a, (A (i a) (j a) : ℂ)) * x j

omit [Fintype J] in
theorem differentiable_entry (i j : J → Fin N) (s : Finset J) :
    Differentiable ℝ (fun A : Mat N => ∏ a ∈ s, (A (i a) (j a) : ℂ)) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using
      (differentiable_const (𝕜 := ℝ) (E := Mat N) (1:ℂ))
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    have hu : Differentiable ℝ (fun A : Mat N => A (i a) (j a)) :=
      (differentiable_apply (𝕜 := ℝ) (F' := fun _ : Fin N => ℝ) (j a)).comp
        (differentiable_apply (F' := fun _ : Fin N => Fin N → ℝ) (i a))
    exact (Complex.differentiable_ofReal.comp hu).mul ih

theorem differentiable_extension (x : Tensor N J) : Differentiable ℝ (extension x) := by
  exact differentiable_pi.mpr fun i =>
    Differentiable.fun_sum fun j _ => (differentiable_entry i j univ).mul (differentiable_const _)

theorem regular {b : ℝ} (h : DegreeLE R b) : Regular R := by
  obtain ⟨n, _, F, hi, he⟩ := h
  intro v
  let L := F.leftInverse.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨L ∘ extension (F v), L.differentiable.comp (differentiable_extension _), fun g => ?_⟩
  change F.leftInverse (rotate g (F v)) = R g v
  rw [← he, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)]

namespace Regular

variable (h : Regular R)

def differential (v : Carrier d) : Mat N →L[ℝ] Carrier d :=
  fderiv ℝ (h v).choose 1

theorem path (v : Carrier d) {r : ℝ → GroupO N} (hr : r 0 = 1)
    {A : Mat N} (ha : HasDerivAt (fun t => (r t).val) A 0) :
    HasDerivAt (fun t => R (r t) v) (differential h v A) 0 := by
  have hd := ((h v).choose_spec.1 1).hasFDerivAt.comp_hasDerivAt_of_eq 0 ha
    (show (1 : Mat N) = (r 0).val by rw [hr]; rfl)
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    ((h v).choose_spec.2 (r t)).symm)

end Regular

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
