module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Derivative
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Griffiths
import Mathlib.Tactic.Linarith

/-! Griffiths inequalities for products of signs with positive exterior signs, in a
region and in infinite volume. The mixed second derivatives of the logarithm of
the density of the quadrant angles are nonnegative at different sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open Filter MeasureTheory
open Mark (Axes)
open Color (amplitude swirl swirlAt)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open QFTModel.ONModel3D.StatisticalMechanics.Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {v : Option (Finset Site)} {η : SpinConfiguration N}
  {a : Site → ℝ} {x y : Site}

/-- The product of the signs at the sites of a list. -/
def word (l : List Site) (ω : Site → Bool) : ℝ := (l.map fun z => sign (ω z)).prod

theorem continuous_word (l : List Site) : Continuous (word l) := by
  induction l with
  | nil => exact continuous_const
  | cons z l ih => exact (Frozen.continuous_sign z).mul ih

theorem exists_monomial {Λ : Finset Site} (l : List Site) : ∃ p : ↥Λ → ℕ, ∀ b : ↥Λ → Bool,
    word l (extend b) = FiniteSpin.monomial p b := by
  induction l with
  | nil => exact ⟨0, fun b => (FiniteSpin.monomial_zero b).symm⟩
  | cons z l ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases hz : z ∈ Λ
    · refine ⟨Pi.single ⟨z, hz⟩ 1 + p, fun b => ?_⟩
      have h1 : FiniteSpin.monomial (Pi.single (⟨z, hz⟩ : ↥Λ) 1) b = DSS.sgn (b ⟨z, hz⟩) := by
        convert monomial_one (V := ↥Λ) ⟨z, hz⟩ b
      rw [FiniteSpin.monomial_add, ← hp, h1]
      change sign (extend b z) * word l (extend b) = _
      rw [show extend b z = b ⟨z, hz⟩ from extend_in b ⟨z, hz⟩]
      rfl
    · refine ⟨p, fun b => ?_⟩
      rw [← hp]
      change sign (extend b z) * word l (extend b) = _
      rw [extend_out b hz]
      exact one_mul _

theorem integral_word_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x)
    (v : Option (Finset Site)) (l : List Site) :
    0 ≤ ∫ ω, word l ω ∂(single β s v a).toMeasure := by
  have hbox (Λ : Finset Site) : 0 ≤ ∫ ω, word l ω ∂(single β s (some Λ) a).toMeasure := by
    rw [integral_some _ _ _ _ (continuous_word l), plus_eq_average]
    obtain ⟨p, hp⟩ := exists_monomial (Λ := Λ) l
    simp only [hp]
    exact average_monomial_nonneg (pairs_nonneg (Frozen.bond_nonneg hβ ha))
      (exterior_nonneg (Frozen.bond_nonneg hβ ha) (Frozen.site_nonneg hs ha)) p
  match v with
  | some Λ => exact hbox Λ
  | none => exact ge_of_tendsto' (tendsto_single hβ ha s (continuous_word l)) hbox

theorem cov_word_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x)
    (v : Option (Finset Site)) (l m : List Site) :
    0 ≤ ∫ ω, word l ω * word m ω ∂(single β s v a).toMeasure -
      (∫ ω, word l ω ∂(single β s v a).toMeasure) *
        ∫ ω, word m ω ∂(single β s v a).toMeasure := by
  have hc : Continuous fun ω => word l ω * word m ω := (continuous_word l).mul (continuous_word m)
  have hbox (Λ : Finset Site) : 0 ≤ ∫ ω, word l ω * word m ω ∂(single β s (some Λ) a).toMeasure -
      (∫ ω, word l ω ∂(single β s (some Λ) a).toMeasure) *
        ∫ ω, word m ω ∂(single β s (some Λ) a).toMeasure := by
    rw [integral_some _ _ _ _ hc, integral_some _ _ _ _ (continuous_word l),
      integral_some _ _ _ _ (continuous_word m), plus_eq_average, plus_eq_average,
      plus_eq_average]
    obtain ⟨p, hp⟩ := exists_monomial (Λ := Λ) l
    obtain ⟨q, hq⟩ := exists_monomial (Λ := Λ) m
    simp only [hp, hq]
    exact cov_monomial_nonneg (pairs_nonneg (Frozen.bond_nonneg hβ ha))
      (exterior_nonneg (Frozen.bond_nonneg hβ ha) (Frozen.site_nonneg hs ha)) p q
  match v with
  | some Λ => exact hbox Λ
  | none => exact ge_of_tendsto' ((tendsto_single hβ ha s hc).sub
      ((tendsto_single hβ ha s (continuous_word l)).mul
        (tendsto_single hβ ha s (continuous_word m)))) hbox

/-- The tension as a nonnegative combination of words. -/
theorem tension_eq_sum (β s : ℝ) (v : Option (Finset Site)) (a : Site → ℝ) (x : Site)
    (ω : Site → Bool) : tension β s v a x ω =
      ∑ z ∈ insert x (adjacent x), (if z = x then (if Free v x then s else 0) else
        if Free v x ∨ Free v z then β * a z else 0) * word (if z = x then [x] else [x, z]) ω := by
  have hn : x ∉ adjacent x := QFTModel.ONModel3D.StatisticalMechanics.Directional.not_adjacent x
  rw [Finset.sum_insert hn, tension]
  simp only [ite_true, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [mul_add, mul_comm (sign (ω x)), Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzx : z ≠ x := fun h => hn (h ▸ hz)
  simp only [hzx, ite_false, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  split_ifs <;> ring

theorem cov_tension_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x)
    (v : Option (Finset Site)) (x y : Site) :
    0 ≤ ∫ ω, tension β s v a x ω * tension β s v a y ω ∂(single β s v a).toMeasure -
      (∫ ω, tension β s v a x ω ∂(single β s v a).toMeasure) *
        ∫ ω, tension β s v a y ω ∂(single β s v a).toMeasure := by
  let c (x z : Site) : ℝ := if z = x then (if Free v x then s else 0) else
    if Free v x ∨ Free v z then β * a z else 0
  let w (x z : Site) : List Site := if z = x then [x] else [x, z]
  have hc (x z : Site) : 0 ≤ c x z := by
    simp only [c]
    split_ifs
    exacts [hs, le_rfl, mul_nonneg hβ (ha z), le_rfl]
  let P := single β s v a
  have hi (l : List Site) : Integrable (word l) P.toMeasure :=
    Frozen.integral_test _ (continuous_word l)
  have hi2 (l m : List Site) : Integrable (fun ω => word l ω * word m ω) P.toMeasure :=
    Frozen.integral_test P ((continuous_word l).mul (continuous_word m))
  have e1 (x : Site) : ∫ ω, tension β s v a x ω ∂P.toMeasure =
      ∑ z ∈ insert x (adjacent x), c x z * ∫ ω, word (w x z) ω ∂P.toMeasure := by
    simp only [tension_eq_sum]
    rw [integral_finsetSum _ fun z _ => (hi _).const_mul _]
    simp only [integral_const_mul]
    rfl
  have e2 : ∫ ω, tension β s v a x ω * tension β s v a y ω ∂P.toMeasure =
      ∑ z ∈ insert x (adjacent x), ∑ z' ∈ insert y (adjacent y), c x z * c y z' *
        ∫ ω, word (w x z) ω * word (w y z') ω ∂P.toMeasure := by
    have e3 (ω : Site → Bool) : tension β s v a x ω * tension β s v a y ω =
        ∑ z ∈ insert x (adjacent x), ∑ z' ∈ insert y (adjacent y), c x z * c y z' *
          (word (w x z) ω * word (w y z') ω) := by
      rw [tension_eq_sum, tension_eq_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ =>
        mul_mul_mul_comm _ _ _ _
    simp only [e3]
    rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun z' _ => (hi2 _ _).const_mul _]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_finsetSum _ fun z' _ => (hi2 _ _).const_mul _]
    simp only [integral_const_mul]
  change 0 ≤ ∫ ω, tension β s v a x ω * tension β s v a y ω ∂P.toMeasure -
    (∫ ω, tension β s v a x ω ∂P.toMeasure) * ∫ ω, tension β s v a y ω ∂P.toMeasure
  rw [e1, e1, e2, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun z _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun z' _ => ?_
  have h := mul_nonneg (mul_nonneg (hc x z) (hc y z'))
    (cov_word_nonneg hβ hs ha v (w x z) (w y z'))
  refine h.trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
