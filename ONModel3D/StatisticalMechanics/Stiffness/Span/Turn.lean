module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Pull
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Raise
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Smooth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The change of the mean signs of a region when the environment is turned at
one site. In the environment both colours are independent, so each mean only
feels the amplitude of its own colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Color (amplitude height swirlAt)
open Directional (adjacent)
open Local (single tension star word Tables Reads pairLaw score)
open Mark (Axes)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {Λ : Finset Site} {k z y : Site} {η : SpinConfiguration N}
  {a : Site → ℝ} {A : Finset Site}

/-- The covariance of a function of the signs with the score. -/
def turn (β : ℝ) (E : Axes N) (Λ : Finset Site) (k : Site) (F : Tables → ℝ)
    (η : SpinConfiguration N) : ℝ :=
  ∫ p, F p * score β 0 E (some Λ) k η p ∂pairLaw β 0 E (some Λ) η -
    (∫ p, F p ∂pairLaw β 0 E (some Λ) η) * ∫ p, score β 0 E (some Λ) k η p ∂pairLaw β 0 E (some Λ) η

theorem continuous_turn {F : Tables → ℝ} (hF : Reads A F) :
    Continuous (turn β E Λ k F) := by
  have h1 (η : SpinConfiguration N) : Reads (A ∪ star k)
      fun p => F p * score β 0 E (some Λ) k η p :=
    (hF.mono Finset.subset_union_left).map₂
      ((Local.reads_score β 0 E (some Λ) k η).mono Finset.subset_union_right) (· * ·)
  exact (Cut.Slope.continuous_pair h1 (fun p => continuous_const.mul
    (Cut.Slope.continuous_score β 0 E (some Λ) k p)) Λ).sub
      ((Cut.Slope.continuous_pair (fun _ => hF) (fun _ => continuous_const) Λ).mul
        (Cut.Slope.continuous_pair (Local.reads_score β 0 E (some Λ) k)
          (Cut.Slope.continuous_score β 0 E (some Λ) k) Λ))

/-- The derivative of an expectation of the signs. -/
theorem hasDerivAt_turn (hβ : 0 ≤ β) {F : Tables → ℝ} (hF : Reads A F)
    (hp : 0 < ⟪E.p, (η k).val⟫_ℝ) (hq : 0 < ⟪E.q, (η k).val⟫_ℝ) :
    HasDerivAt (fun θ => ∫ p, F p ∂pairLaw β 0 E (some Λ) (swirlAt E k θ η))
      (turn β E Λ k F η) 0 := by
  have h := Local.hasDerivAt_pair (s := 0) hβ (some Λ) hp hq (F := fun _ => F) (F' := fun _ => 0)
    (fun _ => hF) fun p => hasDerivAt_const 0 (F p)
  simp only [integral_zero, zero_add] at h
  exact h

theorem integral_first (β : ℝ) (E : Axes N) (Λ : Finset Site) (η : SpinConfiguration N)
    (F : (Site → Bool) → ℝ) : ∫ p, F p.1 ∂pairLaw β 0 E (some Λ) η =
      ∫ ω, F ω ∂(single β 0 (some Λ) (amplitude E.p η)).toMeasure := by
  rw [pairLaw, integral_fun_fst, probReal_univ, one_smul]

theorem integral_second (β : ℝ) (E : Axes N) (Λ : Finset Site) (η : SpinConfiguration N)
    (F : (Site → Bool) → ℝ) : ∫ p, F p.2 ∂pairLaw β 0 E (some Λ) η =
      ∫ ω, F ω ∂(single β 0 (some Λ) (amplitude E.q η)).toMeasure := by
  rw [pairLaw, integral_fun_snd, probReal_univ, one_smul]

theorem integral_split (β : ℝ) (E : Axes N) (Λ : Finset Site) (η : SpinConfiguration N)
    (F G : (Site → Bool) → ℝ) : ∫ p, F p.1 * G p.2 ∂pairLaw β 0 E (some Λ) η =
      (∫ ω, F ω ∂(single β 0 (some Λ) (amplitude E.p η)).toMeasure) *
        ∫ ω, G ω ∂(single β 0 (some Λ) (amplitude E.q η)).toMeasure :=
  integral_prod_mul F G

theorem integrable_tables (β : ℝ) (E : Axes N) (Λ : Finset Site) (η : SpinConfiguration N)
    {F : Tables → ℝ} (hF : Continuous F) : Integrable F (pairLaw β 0 E (some Λ) η) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem turn_first (β : ℝ) (E : Axes N) (Λ : Finset Site) (k z : Site) (η : SpinConfiguration N) :
    turn β E Λ k (fun p => sign (p.1 z)) η =
      -(amplitude E.q η k * pull β (some Λ) (amplitude E.p η) k z) := by
  let S (ω : Site → Bool) := sign (ω z)
  let T := tension β 0 (some Λ) (amplitude E.p η) k
  let R := tension β 0 (some Λ) (amplitude E.q η) k
  have cS : Continuous S := Frozen.continuous_sign z
  have cT : Continuous T := Local.continuous_tension _ _ _ _ _
  have cR : Continuous R := Local.continuous_tension _ _ _ _ _
  have i1 : Integrable (fun p : Tables => amplitude E.p η k * (S p.1 * R p.2))
      (pairLaw β 0 E (some Λ) η) := integrable_tables β E Λ η
    (continuous_const.mul ((cS.comp continuous_fst).mul (cR.comp continuous_snd)))
  have i2 : Integrable (fun p : Tables => amplitude E.q η k * (S p.1 * T p.1))
      (pairLaw β 0 E (some Λ) η) := integrable_tables β E Λ η
    (continuous_const.mul ((cS.comp continuous_fst).mul (cT.comp continuous_fst)))
  have i3 : Integrable (fun p : Tables => amplitude E.p η k * R p.2)
      (pairLaw β 0 E (some Λ) η) := integrable_tables β E Λ η
    (continuous_const.mul (cR.comp continuous_snd))
  have i4 : Integrable (fun p : Tables => amplitude E.q η k * T p.1)
      (pairLaw β 0 E (some Λ) η) := integrable_tables β E Λ η
    (continuous_const.mul (cT.comp continuous_fst))
  have e1 (p : Tables) : sign (p.1 z) * score β 0 E (some Λ) k η p =
      amplitude E.p η k * (S p.1 * R p.2) - amplitude E.q η k * (S p.1 * T p.1) := by
    simp only [score, S, R, T]
    ring
  rw [turn]
  simp only [e1]
  simp only [score]
  rw [integral_sub i1 i2, integral_sub i3 i4, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_split, integral_first β E Λ η T,
    integral_second β E Λ η R, integral_first β E Λ η fun ω => S ω * T ω,
    integral_first β E Λ η fun ω => sign (ω z), pull]
  ring

theorem turn_second (β : ℝ) (E : Axes N) (Λ : Finset Site) (k z : Site) (η : SpinConfiguration N) :
    turn β E Λ k (fun p => sign (p.2 z)) η =
      amplitude E.p η k * pull β (some Λ) (amplitude E.q η) k z := by
  let S (ω : Site → Bool) := sign (ω z)
  let T := tension β 0 (some Λ) (amplitude E.p η) k
  let R := tension β 0 (some Λ) (amplitude E.q η) k
  have cS : Continuous S := Frozen.continuous_sign z
  have cT : Continuous T := Local.continuous_tension _ _ _ _ _
  have cR : Continuous R := Local.continuous_tension _ _ _ _ _
  have i1 : Integrable (fun p : Tables => amplitude E.p η k * (S p.2 * R p.2))
      (pairLaw β 0 E (some Λ) η) := integrable_tables β E Λ η
    (continuous_const.mul ((cS.comp continuous_snd).mul (cR.comp continuous_snd)))
  have i2 : Integrable (fun p : Tables => amplitude E.q η k * (T p.1 * S p.2))
      (pairLaw β 0 E (some Λ) η) := integrable_tables β E Λ η
    (continuous_const.mul ((cT.comp continuous_fst).mul (cS.comp continuous_snd)))
  have i3 : Integrable (fun p : Tables => amplitude E.p η k * R p.2)
      (pairLaw β 0 E (some Λ) η) := integrable_tables β E Λ η
    (continuous_const.mul (cR.comp continuous_snd))
  have i4 : Integrable (fun p : Tables => amplitude E.q η k * T p.1)
      (pairLaw β 0 E (some Λ) η) := integrable_tables β E Λ η
    (continuous_const.mul (cT.comp continuous_fst))
  have e1 (p : Tables) : sign (p.2 z) * score β 0 E (some Λ) k η p =
      amplitude E.p η k * (S p.2 * R p.2) - amplitude E.q η k * (T p.1 * S p.2) := by
    simp only [score, S, R, T]
    ring
  rw [turn]
  simp only [e1]
  simp only [score]
  rw [integral_sub i1 i2, integral_sub i3 i4, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_split, integral_first β E Λ η T,
    integral_second β E Λ η R, integral_second β E Λ η fun ω => S ω * R ω,
    integral_second β E Λ η fun ω => sign (ω z), pull]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
