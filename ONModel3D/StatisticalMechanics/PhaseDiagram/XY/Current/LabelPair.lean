module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.UniformOn

/-! Uniform numbering conditional on the two currents. On a finite box,
the resulting density has a common factorial per bond. On a crossing
bond any blue copy has zero weight. Both charge insertions are arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory
open scoped ENNReal

def uniform (k : Kind → ℕ) : ProbabilityMeasure (Fibre k) := by
  letI : Nonempty (Fibre k) := Fintype.card_pos_iff.mp (card_fibre_pos k)
  exact ⟨ProbabilityTheory.uniformOn Set.univ,inferInstance⟩

theorem uniform_singleton (k : Kind → ℕ) (t : Fibre k) :
    (uniform k).toMeasure {t} = (Fintype.card (Fibre k) : ℝ≥0∞)⁻¹ := by
  change ProbabilityTheory.uniformOn Set.univ {t} = _
  rw [ProbabilityTheory.uniformOn_univ,Measure.count_singleton,one_div]

/-- A countable state space independent of the multiplicities supplied by the two laws. -/
abbrev BondTape := Σ m, Tape m

instance : MeasurableSingletonClass BondTape where
  measurableSet_singleton t := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro m
    change MeasurableSet ((Sigma.mk m : Tape m → BondTape) ⁻¹' {t})
    exact .of_discrete

def tag {k : Kind → ℕ} (t : Fibre k) : BondTape := ⟨_,t.val⟩

def tally (u : BondTape) : Kind → ℕ := counts u.2

@[simp] theorem tally_tag {k : Kind → ℕ} (t : Fibre k) : tally (tag t) = k := t.property

theorem tag_injective {k : Kind → ℕ} : Function.Injective (tag (k := k)) := by
  intro t u h
  exact Subtype.ext (sigma_mk_injective (β := Tape) (i := ∑ i, k i) h)

theorem mem_range_tag (k : Kind → ℕ) (u : BondTape) :
    u ∈ Set.range (tag (k := k)) ↔ tally u = k := by
  constructor
  · rintro ⟨t,rfl⟩
    exact tally_tag t
  · rcases u with ⟨m,v⟩
    intro h
    change counts v = k at h
    have hm : ∑ i, k i = m := by rw [← h,sum_counts]
    subst m
    exact ⟨⟨v,h⟩,rfl⟩

def draw (k : Kind → ℕ) : ProbabilityMeasure BondTape := (uniform k).map tag

theorem draw_singleton (k : Kind → ℕ) (u : BondTape) :
    (draw k).toMeasure {u} =
      if tally u = k then (Fintype.card (Fibre k) : ℝ≥0∞)⁻¹ else 0 := by
  rw [draw,ProbabilityMeasure.toMeasure_map,Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton u)]
  split
  · rename_i h
    obtain ⟨t,rfl⟩ := (mem_range_tag k u).mpr h
    have ht : (tag (k := k)) ⁻¹' {tag t} = {t} := by
      ext v
      exact tag_injective.eq_iff
    rw [ht,uniform_singleton]
  · rename_i h
    rw [Set.preimage_singleton_eq_empty.mpr (mt (mem_range_tag k u).mp h),measure_empty]

theorem draw_tally (k : Kind → ℕ) : ∀ᵐ u ∂(draw k).toMeasure, tally u = k := by
  rw [draw,ProbabilityMeasure.toMeasure_map,ae_map_iff
    (measurable_of_countable _).aemeasurable (MeasurableSet.of_discrete)]
  exact Filter.Eventually.of_forall tally_tag

variable {E : Type}

def joint (r b : Arrow E → ℕ) (e : E) (i : Kind) : ℕ :=
  match i.1 with
  | .red => r (e,i.2)
  | .blue => b (e,i.2)

private theorem colours : (Finset.univ : Finset Colour) = {.red,.blue} := by decide

theorem sum_joint (r b : Arrow E → ℕ) (e : E) :
    ∑ i, joint r b e i = count r e + count b e := by
  rw [Fintype.sum_prod_type,colours,Finset.sum_pair (show Colour.red ≠ .blue by decide)]
  simp only [Fintype.sum_bool]
  rfl

variable [Fintype E]

def independent (k : E → Kind → ℕ) : ProbabilityMeasure (∀ e, Fibre (k e)) :=
  ProbabilityMeasure.pi (fun e => uniform (k e))

theorem independent_singleton [DecidableEq E] (k : E → Kind → ℕ) (t : ∀ e, Fibre (k e)) :
    (independent k).toMeasure.real {t} = (Fintype.card (∀ e, Fibre (k e)) : ℝ)⁻¹ := by
  rw [measureReal_def,independent,ProbabilityMeasure.toMeasure_pi,Measure.pi_singleton,
    ENNReal.toReal_prod,Fintype.card_pi,Nat.cast_prod]
  simp only [uniform_singleton,ENNReal.toReal_inv,ENNReal.toReal_natCast,Finset.prod_inv_distrib]

theorem joint_weight (A : E → ℝ) (r b : Arrow E → ℕ) :
    weight (rate A) r * weight (rate A) b = ∏ e, weight (fun _ => A e / 2) (joint r b e) := by
  rw [weight,weight,Fintype.prod_prod_type,Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [weight,Fintype.prod_prod_type,colours,Finset.prod_pair (show Colour.red ≠ .blue by decide)]
  rfl

theorem pair_weight (A : E → ℝ) (r b : Arrow E → ℕ) (t : ∀ e, Fibre (joint r b e)) :
    weight (rate A) r * weight (rate A) b * (independent (joint r b)).toMeasure.real {t} =
      weight (fun e => A e / 2) (fun e => count r e + count b e) := by
  classical
  rw [independent_singleton,← div_eq_mul_inv,joint_weight,weight_prod]
  simp only [sum_joint]

variable {Λ : Finset Site}

def BlueInside (b : Multiplicity Λ) : Prop :=
  ∀ a : Arrow ↥(incidentBonds Λ), b a ≠ 0 → a.1.val.1 ∈ Λ ∧ target a.1.val ∈ Λ

open scoped Classical in
theorem blue_weight (β : ℝ) (b : Multiplicity Λ) :
    weight (rate (interaction .blue β Λ)) b =
      if BlueInside b then weight (rate (interaction .red β Λ)) b else 0 := by
  split
  · rename_i h
    apply Finset.prod_congr rfl
    intro a _
    by_cases ha : b a = 0
    · rw [ha,pow_zero,pow_zero]
    · obtain ⟨hx,hy⟩ := h a ha
      rw [rate,rate,interaction_eq .blue β a.1 hx hy,interaction_eq .red β a.1 hx hy]
  · rename_i h
    unfold BlueInside at h
    obtain ⟨a,ha⟩ := not_forall.mp h
    obtain ⟨hpos,hout⟩ := not_imp.mp ha
    have hz : interaction .blue β Λ a.1 = 0 := ite_eq_right hout
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    rw [rate,hz,zero_div,zero_pow hpos,zero_div]

open scoped Classical in
theorem box_weight (β : ℝ) (r b : Multiplicity Λ) (t : ∀ e, Fibre (joint r b e)) :
    weight (rate (interaction .red β Λ)) r * weight (rate (interaction .blue β Λ)) b *
        (independent (joint r b)).toMeasure.real {t} =
      if BlueInside b then weight (fun _ => β/2) (fun e => count r e + count b e) else 0 := by
  rw [blue_weight]
  split
  · exact pair_weight (interaction .red β Λ) r b t
  · rw [mul_zero,zero_mul]

open scoped Classical in
theorem box_mass (β : ℝ) (p q : Charge ↥Λ) (r b : Multiplicity Λ)
    (t : ∀ e, Fibre (joint r b e)) :
    mass (bondCharge Λ) (interaction .red β Λ) p r *
        mass (bondCharge Λ) (interaction .blue β Λ) q b *
        (independent (joint r b)).toMeasure.real {t} =
      if p * monomial (direction (bondCharge Λ)) r = 1 ∧
          q * monomial (direction (bondCharge Λ)) b = 1 ∧ BlueInside b then
        weight (fun _ => β/2) (fun e => count r e + count b e) /
          (partition (bondCharge Λ) (interaction .red β Λ) 1 *
            partition (bondCharge Λ) (interaction .blue β Λ) 1)
      else 0 := by
  rw [mass,mass,div_mul_div_comm,div_mul_eq_mul_div]
  by_cases hr : p * monomial (direction (bondCharge Λ)) r = 1
  · by_cases hb : q * monomial (direction (bondCharge Λ)) b = 1
    · simp only [sector,hr,hb,ite_true,true_and,box_weight]
      split
      · rfl
      · exact zero_div _
    · simp [sector,hb]
  · simp [sector,hr]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
