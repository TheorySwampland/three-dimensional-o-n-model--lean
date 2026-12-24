module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Route
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Amplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Boxes in which some fixed path has a small product of amplitudes. Several
separated boxes are rarely all of this kind, and in every other box a single
low site forces all heights to be small, road.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open MeasureTheory
open Color
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {a : A → Site → ℝ} {B β q : ℝ} {r : ℕ} {c u v : Site}

/-- The product of the amplitudes over distinct sites has a square root tail,
with a constant factor for each site. -/
def HasProduct (P : Measure A) (a : A → Site → ℝ) (B : ℝ) : Prop :=
  ∀ (I : Finset Site) (q : ℝ), 0 < q → P.real {ω | ∏ x ∈ I, a ω x ≤ q} ≤ 2 * √q * B ^ I.card

/-- Some fixed path in the box has a product of amplitudes at most q. -/
def Stuck (a : Site → ℝ) (r : ℕ) (q : ℝ) (c : Site) : Prop :=
  ∃ u ∈ move c (box r), ∃ v ∈ move c (box r), ∏ x ∈ route c r u v, a x ≤ q

theorem stuck_le (hp : HasProduct P a B) (hB : 1 ≤ B) (ha : ∀ ω x, 0 ≤ a ω x) (hq : 0 < q)
    {T : Finset Site} (hT : Scalar.Separated r T) :
    P.real {ω | ∀ c ∈ T, Stuck (a ω) r q c} ≤
      2 * ((2*(r:ℝ)+1) ^ 6 * (√q * B ^ (6*r+1))) ^ T.card := by
  let F := ↥T → ↥(box r) × ↥(box r)
  let I (f : F) : Finset Site := Finset.univ.biUnion fun c : ↥T =>
    route c.val r (c.val + (f c).1.val) (c.val + (f c).2.val)
  have hd (f : F) : ((Finset.univ : Finset ↥T) : Set ↥T).PairwiseDisjoint fun c =>
      route c.val r (c.val + (f c).1.val) (c.val + (f c).2.val) := fun c _ d _ hcd =>
    (hT c.property d.property fun h => hcd (Subtype.ext h)).mono (route_subset _ _ _ _)
      (route_subset _ _ _ _)
  have hI (f : F) : (I f).card ≤ (6*r+1) * T.card := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (6*r+1) fun c _ =>
      route_card _ _ _ _).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  have hsub : {ω | ∀ c ∈ T, Stuck (a ω) r q c} ⊆
      ⋃ f ∈ (Finset.univ : Finset F), {ω | ∏ x ∈ I f, a ω x ≤ q ^ T.card} := by
    intro ω hω
    have h (c : ↥T) : ∃ p : ↥(box r) × ↥(box r),
        ∏ x ∈ route c.val r (c.val + p.1.val) (c.val + p.2.val), a ω x ≤ q := by
      obtain ⟨u, hu, v, hv, h⟩ := hω c.val c.property
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact ⟨(⟨u', hu'⟩, ⟨v', hv'⟩), h⟩
    choose f hf using h
    simp only [Set.mem_iUnion]
    refine ⟨f, Finset.mem_univ _, ?_⟩
    change ∏ x ∈ I f, a ω x ≤ q ^ T.card
    rw [Finset.prod_biUnion (hd f), ← Fintype.card_coe T, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun c _ => Finset.prod_nonneg fun x _ => ha ω x) fun c _ => hf c
  have hone (f : F) : P.real {ω | ∏ x ∈ I f, a ω x ≤ q ^ T.card} ≤
      2 * (√q * B ^ (6*r+1)) ^ T.card := by
    refine (hp (I f) _ (pow_pos hq _)).trans ?_
    rw [mul_pow, ← pow_mul, mul_assoc, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, mul_comm (T.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (hI f))
      (Real.rpow_nonneg hq.le _)) zero_le_two
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun f _ => hone f).trans_eq ?_))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Pressure.box_card, nsmul_eq_mul, mul_pow _ (√q * _), Nat.cast_pow, Nat.cast_mul]
  push_cast
  rw [← pow_add]
  ring

/-- In a box which is not stuck a low site makes every height small. -/
theorem height_of_not_stuck {a : Site → ℝ} (hβ : 0 < β) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (hq : 0 < q) (hs : ¬ Stuck a r q c) (hu : u ∈ move c (box r)) (hv : v ∈ move c (box r)) :
    height β 0 a v ≤ height β 0 a u / (Real.tanh β ^ (6*r) * q ^ 2) := by
  have ht : 0 < Real.tanh β := tanh_pos hβ
  simp only [Stuck, not_exists, not_and, not_le] at hs
  have h := height_route hβ.le le_rfl ha hu hv
  have hp := pow_le_pow_left₀ hq.le (hs u hu v hv).le 2
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) ?_) h
  exact height_nonneg hβ.le le_rfl (fun x => (ha x).1) v

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
