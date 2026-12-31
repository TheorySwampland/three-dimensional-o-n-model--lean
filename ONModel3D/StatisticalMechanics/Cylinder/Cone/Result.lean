module

public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Polar
import Mathlib.Tactic

/-! The four-point estimate at every positive field. This includes the
constant mode, arbitrary choices of the two spin components, and all
torus sizes. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.Critical.Activation (fieldLaw)
open Shape (centeredValue)
open FixedCenter.Large (prismMap)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β h ρ m C : ℝ}

theorem square (hβ : 0 ≤ β) (p : Site →+ T) (hh : 0 < h)
    {g : Fin N → T → ℝ} (hC : 0 < C) (hg : ∀ i x, |g i x| ≤ C) :
    let μ := (fieldLaw β p (0 : Fin N) h).toMeasure
    (∫ σ, centeredValue μ (linear g) σ ^ 2 ∂μ) ≤
      4 * (8*N.val*C)^2 * Fintype.card T / h := by
  intro μ
  obtain ⟨L, hL⟩ := (centered_disk hβ p hh hC hg).branch
  have he := hL.cauchy 2
  rw [hL.second ((continuous_linear g).sub continuous_const)
    (centered_zero _ (continuous_linear g)), Complex.norm_real, Real.norm_eq_abs] at he
  refine (le_abs_self _).trans (he.trans_eq ?_)
  have hn := N.pos
  norm_num [Nat.factorial, radius]
  field_simp
  ring

theorem pair (hβ : 0 ≤ β) (p : Site →+ T) (hh : 0 < h)
    {u v : Fin N → T → ℝ} (hu : ∀ i x, |u i x| ≤ 1) (hv : ∀ i x, |v i x| ≤ 1) :
    |Shape.fourth (fieldLaw β p (0 : Fin N) h).toMeasure (linear u) (linear v)| ≤
      (48 * (8*N.val*2)^4) * Fintype.card T / h^3 := by
  have ha (i : Fin N) (x : T) : |(u+v) i x| ≤ 2 :=
    (abs_add_le _ _).trans ((add_le_add (hu i x) (hv i x)).trans_eq (by norm_num))
  have hs (i : Fin N) (x : T) : |(u-v) i x| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hu i x) (hv i x)).trans_eq (by norm_num))
  refine fourth_bound _ (continuous_linear u) (continuous_linear v)
    (diagonal_bound hβ p hh two_pos (fun i x => (hu i x).trans one_le_two))
    (diagonal_bound hβ p hh two_pos (fun i x => (hv i x).trans one_le_two)) ?_ ?_
  · rw [← linear_add]
    exact diagonal_bound hβ p hh two_pos ha
  · rw [← linear_sub]
    exact diagonal_bound hβ p hh two_pos hs

theorem fourth (N : ℕ+) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hm : 0 < m)
    (r : ℕ) [NeZero r] : Shape.Cone N β ρ m r := by
  have hn := N.pos
  refine ⟨48 * (8*N.val*2:ℝ)^4, by positivity, ?_⟩
  intro L t ht i j f g hf hg
  have hh : 0 < Shape.field L ρ m t := by
    have := Shape.width_pos L
    unfold Shape.field
    positivity
  have he := pair hβ (prismMap (r * L.val) L.val) hh (bound_single (i := i) hf)
    (bound_single (i := j) hg)
  rw [linear_single, linear_single, Shape.card_period] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
