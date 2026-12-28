module

public import ONModel3D.Definition
public import UniqueCFT.Lattice.Report.Law
public import UniqueCFT.Observation.CellLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! A finite letter at each site, with independent private randomness conditional
on the input. A lower bound for the private probabilities survives arbitrary
conditioning on the exterior letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory ProbabilityTheory UniqueCFT.Report UniqueCFT.Observation
open scoped Classical ENNReal

variable {A Ω : Type*} [MeasurableSpace Ω]

/-- The actual law on all sites. -/
abbrev Letters (A : Type*) [MeasurableSpace A] := ProbabilityMeasure (Site → A)

/-- Entries of the analytic table need not be positive a priori. -/
abbrev Table (A : Type*) := ∀ s : Finset Site, (↥s → A) → ℝ

/-- Real entries of all finite marginals in one probability law. -/
def entries [MeasurableSpace A] (q : Letters A) : Table A :=
  fun s a => q.toMeasure.real (cylinder s {a})

/-- A private reading of a hidden sample at each site. -/
structure Sensor (Ω A : Type*) [MeasurableSpace Ω] [Fintype A] where
  read : Ω → Site → Law A
  measurable : ∀ i a, Measurable fun x => (read x i).mass a

/-- Event determined by an arbitrary measurable test of the exterior. -/
def outside (s : Finset Site) (B : Set (↥(↑s : Set Site)ᶜ → A)) : Set (Site → A) :=
  (↑s : Set Site)ᶜ.domRestrict ⁻¹' B

/-- Every prescribed pattern has at least the product lower bound, even
after observing any event in the exterior. -/
def Lower [MeasurableSpace A] (q : Letters A) (κ : ℝ) : Prop :=
  ∀ (s : Finset Site) (a : ↥s → A) (B : Set (↥(↑s : Set Site)ᶜ → A)), MeasurableSet B →
    ENNReal.ofReal (κ ^ s.card) * q.toMeasure (outside s B) ≤
      q.toMeasure (cylinder s {a} ∩ outside s B)

theorem Lower.entries [MeasurableSpace A] {q : Letters A} {κ : ℝ} (h : Lower q κ)
    (s : Finset Site) (a : ↥s → A) : κ ^ s.card ≤ entries q s a := by
  have h' := h s a Set.univ MeasurableSet.univ
  simp only [outside, Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h'
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h'

namespace Sensor

variable [Fintype A] [MeasurableSpace A] (U : Sensor Ω A)

/-- Distribution of the entire table conditional on the hidden sample. -/
def given (x : Ω) : Measure (Site → A) :=
  Measure.infinitePi (fun i => finiteLaw (U.read x i).mass)

instance (x : Ω) : IsProbabilityMeasure (U.given x) := by
  have h (i : Site) : IsProbabilityMeasure (finiteLaw (U.read x i).mass) :=
    finiteLaw_probability (fun a => ((U.read x i).positive a).le) (U.read x i).total
  unfold given
  infer_instance

variable [MeasurableSingletonClass A]

theorem given_restrict (x : Ω) (s : Finset Site) :
    (U.given x).map s.restrict =
      finiteLaw (Law.array (fun i : ↥s => U.read x i)).mass := by
  have h (i : Site) : IsProbabilityMeasure (finiteLaw (U.read x i).mass) :=
    finiteLaw_probability (fun a => ((U.read x i).positive a).le) (U.read x i).total
  apply Measure.ext_of_singleton
  intro a
  rw [given, Measure.infinitePi_map_restrict, Measure.pi_singleton]
  simp only [finiteLaw, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
    tsum_fintype]
  simp [Set.indicator]
  exact (ENNReal.ofReal_prod_of_nonneg (fun (i : ↥s) _ => ((U.read x i).positive (a i)).le)).symm

theorem given_cylinder (x : Ω) (s : Finset Site) (a : ↥s → A) :
    U.given x (cylinder s {a}) = ENNReal.ofReal (∏ i : ↥s, (U.read x i).mass (a i)) := by
  rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict s)
    (measurableSet_singleton a), given_restrict]
  simp [finiteLaw, Set.indicator, Law.array]

theorem measurable_given : Measurable U.given := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => Measurable fun x => U.given x t)
    (s := measurableCylinders (fun _ : Site => A)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) ?_ ?_ ?_
  · intro t ht
    obtain ⟨s, S, hs, rfl⟩ := (mem_measurableCylinders t).mp ht
    have hh (x : Ω) : U.given x (cylinder s S) =
        finiteLaw (Law.array (fun i : ↥s => U.read x i)).mass S := by
      rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict s) hs, given_restrict]
    simp only [hh,
      finiteLaw, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
      tsum_fintype, Law.array]
    apply Finset.measurable_sum
    intro a _
    exact (Finset.measurable_prod _ (fun (i : ↥s) _ => U.measurable i (a i))).ennreal_ofReal.mul
      measurable_const
  · intro t ht h
    simpa only [measure_compl ht (measure_ne_top _ _), measure_univ] using
      (Measurable.const_sub h (1 : ℝ≥0∞))
  · intro f hd hf h
    simpa only [measure_iUnion hd hf] using Measurable.tsum h

/-- A single probability law for all finite observations. -/
def draw (μ : ProbabilityMeasure Ω) : Letters A :=
  ⟨μ.toMeasure.bind U.given, ⟨by
    rw [Measure.bind_apply MeasurableSet.univ U.measurable_given.aemeasurable]
    simp⟩⟩

theorem draw_apply (μ : ProbabilityMeasure Ω) {D : Set (Site → A)} (hD : MeasurableSet D) :
    (U.draw μ).toMeasure D = ∫⁻ x, U.given x D ∂μ.toMeasure :=
  Measure.bind_apply hD U.measurable_given.aemeasurable

/-- Exact likelihood of each observation as an integral over the hidden law. -/
theorem draw_entries (μ : ProbabilityMeasure Ω) (s : Finset Site) (a : ↥s → A) :
    entries (U.draw μ) s a =
      ∫ x, ∏ i : ↥s, (U.read x i).mass (a i) ∂μ.toMeasure := by
  let f (x : Ω) := ∏ i : ↥s, (U.read x i).mass (a i)
  have hpos (x : Ω) : 0 ≤ f x :=
    Finset.prod_nonneg fun i _ => ((U.read x i).positive (a i)).le
  have hf : Measurable f :=
    Finset.measurable_prod _ fun i _ => U.measurable i (a i)
  have hi : Integrable f μ.toMeasure := by
    refine (integrable_const (μ := μ.toMeasure) (1 : ℝ)).mono' hf.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hpos x)]
    exact (Law.array fun i : ↥s => U.read x i).le_one a
  have ha : MeasurableSet (cylinder (α := fun _ : Site => A) s {a}) :=
    (measurableSet_singleton a).preimage (Finset.measurable_restrict _)
  rw [entries, Measure.real_def, draw_apply U μ ha]
  simp_rw [given_cylinder]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall hpos) hi.aestronglyMeasurable).symm

theorem given_inter (x : Ω) (s : Finset Site) (a : ↥s → A)
    {B : Set (↥(↑s : Set Site)ᶜ → A)} (hB : MeasurableSet B) :
    U.given x (cylinder s {a} ∩ outside s B) =
      U.given x (cylinder s {a}) * U.given x (outside s B) := by
  have h (i : Site) : IsProbabilityMeasure (finiteLaw (U.read x i).mass) :=
    finiteLaw_probability (fun a => ((U.read x i).positive a).le) (U.read x i).total
  have hi : iIndepFun (fun i (y : Site → A) => y i) (U.given x) :=
    iIndepFun_infinitePi (P := fun i => finiteLaw (U.read x i).mass)
      (X := fun _ => id) (fun _ => measurable_id)
  exact (hi.indepFun_set (↑s : Set Site) (↑s : Set Site)ᶜ disjoint_compl_right
    (fun i => measurable_pi_apply i)).measure_inter_preimage_eq_mul {a} B
      (measurableSet_singleton _) hB

theorem lower (μ : ProbabilityMeasure Ω) {κ : ℝ} (hk : 0 ≤ κ)
    (h : ∀ x i a, κ ≤ (U.read x i).mass a) : Lower (U.draw μ) κ := by
  intro s a B hB
  have hb : MeasurableSet (outside s B) :=
    hB.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
  have ha : MeasurableSet (cylinder (α := fun _ : Site => A) s {a}) :=
    (measurableSet_singleton a).preimage (Finset.measurable_restrict _)
  rw [draw_apply U μ hb, draw_apply U μ (ha.inter hb),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [given_inter U x s a hB, given_cylinder]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hk)
    (fun (i : ↥s) _ => h x i (a i))

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
