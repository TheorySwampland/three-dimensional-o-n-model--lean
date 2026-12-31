module

public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.BondMirror
import Mathlib.Tactic

/-! Bond reflection positivity for a cyclic factor of an arbitrary even prism,
including the homogeneous field in the reflected test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation
open FixedCenter.Large.Spectrum (Mirror step)
open Concentration (Axis mirror_lower)
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] {p : Site →+ T}
  {d : Fin 3} {n : ℕ} [NeZero n] (A : Axis (step p) d n)

theorem reflect_lower (hn : Even n) (x : T) :
    A.lower 0 (A.reflect 0 x) ↔ ¬ A.lower 0 x := by
  rw [Axis.lower, Axis.lower, A.reflected, mirror_lower hn]

/-- A crossing bond is paid for by the joint kernel. Every other bond
is carried wholly by the half containing its endpoints. -/
def mirror (hn : Even n) : Mirror p d where
  map := A.reflect 0
  involutive := A.involutive 0
  lateral x j hj := A.reflect_side 0 x hj
  normal x := eq_sub_of_add_eq (A.reflect_main 0 x)
  half := {x | A.lower 0 x}
  cover x := (em (A.lower 0 x)).imp_right (reflect_lower A hn x).mpr
  fixed x hx hy := ((reflect_lower A hn x).mp hy hx).elim
  share x j := if A.lower 0 x ∧ A.lower 0 (x + step p j) then 1 else 0
  inside x j h := by
    by_contra hc
    exact h (ite_eq_right hc)
  lateral_share x j hj := by
    have hs : A.lower 0 (x + step p j) ↔ A.lower 0 x := by
      simp only [Axis.lower, map_add, A.other j hj, add_zero]
    rw [← A.reflect_side 0 x hj, reflect_lower A hn, reflect_lower A hn, hs]
    by_cases hx : A.lower 0 x <;> simp [hx]
  normal_share x hx := by
    have hs : A.lower 0 x ↔ A.lower 0 (x + step p d) := by
      by_contra hc
      have he := (A.cross 0 hn x d hc).2
      exact hx (by rw [← A.reflect_main 0 x, he])
    have he := eq_sub_of_add_eq (A.reflect_main 0 x)
    rw [sub_add_cancel, ← he, reflect_lower A hn, reflect_lower A hn, ← hs]
    by_cases h : A.lower 0 x <;> simp [h]
  joined_share x hx := by
    rw [sub_add_cancel, ← hx, add_sub_cancel_right, hx, reflect_lower A hn]
    simp

/-- Site reflection reverses the frequency along this axis. -/
def reverse : T ≃+ T where
  toFun x := x - A.lift (A.coord x + A.coord x)
  invFun x := x - A.lift (A.coord x + A.coord x)
  left_inv x := by simp only [map_sub, A.right, map_add]; abel
  right_inv x := by simp only [map_sub, A.right, map_add]; abel
  map_add' x y := by simp only [map_add]; abel

omit [NeZero n] in
theorem reverse_apply (x : T) :
    reverse A x = x - A.lift (A.coord x + A.coord x) := rfl

omit [NeZero n] in
theorem preserves : QuantumFieldTheory.SpinField.Critical.PreservesBonds p
    (reverse A) (Equiv.refl _) := by
  intro j
  change reverse A (step p j) = step p j ∨ reverse A (step p j) = -step p j
  by_cases hj : j = d
  · subst j
    right
    rw [reverse_apply, A.coord_unit, map_add, A.unit]
    abel
  · left
    rw [reverse_apply, A.other j hj, add_zero, map_zero, sub_zero]

variable [Fintype T]

theorem reflection (hn : Even n) {β : ℝ} (hβ : 0 ≤ β) (e : Fin N) (h : ℝ)
    {F : (T → Spin N) → ℝ} (hc : Continuous F) (hd : DependsOn F {x | A.lower 0 x}) :
    0 ≤ ∫ σ, F σ * F (σ ∘ A.reflect 0) ∂(fieldLaw β p e h).toMeasure := by
  let W (σ : T → Spin N) := ∑ x, if A.lower 0 x then (σ x).val e else 0
  have hw : Continuous W := by
    refine continuous_finsetSum _ fun x _ => ?_
    split_ifs
    · exact (EuclideanSpace.proj e).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply x))
    · exact continuous_const
  have ht (σ : T → Spin N) : total e σ = W σ + W (σ ∘ A.reflect 0) := by
    unfold total W
    rw [← (mirror A hn).equiv.sum_comp (fun x =>
      if A.lower 0 x then ((σ ∘ A.reflect 0) x).val e else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (σ x).val e = _ + if A.lower 0 (A.reflect 0 x) then
      (σ (A.reflect 0 (A.reflect 0 x))).val e else 0
    rw [reflect_lower A hn, A.involutive]
    by_cases hx : A.lower 0 x <;> simp [hx]
  let G (σ : T → Spin N) := F σ * Real.exp (h * W σ)
  have hg : Continuous G := hc.mul (hw.const_mul _).rexp
  have hdg : DependsOn G (mirror A hn).half := by
    intro σ τ he
    have hW : W σ = W τ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [he x hx]
      · rfl
    simp only [G, hd he, hW]
  rw [integral_fieldLaw]
  refine div_nonneg (((mirror A hn).integral_nonneg hβ hg hdg).trans_eq ?_)
    (fieldFactor_pos _ _ _ _).le
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [ht, mul_add, Real.exp_add]
  exact mul_mul_mul_comm _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear
end
