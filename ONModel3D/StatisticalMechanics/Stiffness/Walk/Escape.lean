module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Passage
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The paths which move in a finite set and stop at the retained set. A path which
leaves the finite set first is rare, and the mean value at the start is at most
the values on the retained set, the loss, and the values at these rare exits,
continuity/road.md section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set ProbabilityTheory
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open Retain (kept obstacle block IsStationary)
open scoped ENNReal Classical

variable {N : ℕ+} {β t C c : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {S B : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W r : Site → SpinConfiguration N → ℝ}

theorem measurableSet_state {A : Set (State N)} (h : ∀ x, MeasurableSet {η | (x, η) ∈ A}) :
    MeasurableSet A :=
  measurableSet_setOfPred.mpr (measurable_state (f := fun z => z ∈ A) fun x =>
    measurableSet_setOfPred.mp (h x))

/-- The states over S which are not retained. -/
def free (β : ℝ) (E : Axes N) (t : ℝ) (S : Finset Site) : Set (State N) :=
  {z | z.1 ∈ S ∧ z.1 ∉ kept β E t z.2}

/-- The states at one site which are not retained. -/
def gate (β : ℝ) (E : Axes N) (t : ℝ) (y : Site) : Set (State N) :=
  {z | z.1 = y ∧ z.1 ∉ kept β E t z.2}

/-- The retained states over B. -/
def held (β : ℝ) (E : Axes N) (t : ℝ) (B : Finset Site) : Set (State N) :=
  {z | z.1 ∈ B ∧ z.1 ∈ kept β E t z.2}

theorem measurableSet_free (h : IsStationary β E t) (S : Finset Site) :
    MeasurableSet (free β E t S) := measurableSet_state fun x =>
  (MeasurableSet.const (x ∈ S)).inter (h.measurable_kept x).compl

theorem measurableSet_gate (h : IsStationary β E t) (y : Site) :
    MeasurableSet (gate β E t y) := measurableSet_state fun x =>
  (MeasurableSet.const (x = y)).inter (h.measurable_kept x).compl

theorem measurableSet_held (h : IsStationary β E t) (B : Finset Site) :
    MeasurableSet (held β E t B) := measurableSet_state fun x =>
  (MeasurableSet.const (x ∈ B)).inter (h.measurable_kept x)

theorem disjoint_gate (hy : y ∉ S) : Disjoint (free β E t S) (gate β E t y) :=
  disjoint_left.mpr fun _ h1 h2 => hy (h2.1 ▸ h1.1)

/-- The conclusion of the block estimate for two environments. -/
def Blocks (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (t C c : ℝ) :
    Prop := ∀ (Q : Measure (SpinConfiguration N × SpinConfiguration N)) (K : ℝ≥0∞),
  1 ≤ K → K ≠ ∞ → Q.map Prod.fst ≤ K • (shade E ν).toMeasure →
    Q.map Prod.snd ≤ K • (shade E ν).toMeasure →
      (∀ᵐ w ∂Q, Tame (obstacle β E t w.1 w.2)) ∧
      ∀ (x : Site) (l : ℕ), Q {w | ∃ y ∈ block (obstacle β E t w.1 w.2) x,
          ∃ z ∈ block (obstacle β E t w.1 w.2) x, (l:ℝ) ≤ dist y z} ≤
        K * ENNReal.ofReal (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ))))

/-- A path which reaches a distant site before the retained set is rare. -/
theorem Walks.passage_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hb : Blocks β E ν t C c) (hSB : S ⊆ B) (hx : x ∈ B) (hy : y ∈ B) (hyS : y ∉ S) {l : ℕ}
    (hl : (l:ℝ) ≤ dist x y) :
    passage h.nonneg E ν (measurableSet_free hs S) (measurableSet_gate hs y) x univ ≤
      excess β B * ENNReal.ofReal (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))) := by
  have hA := measurableSet_free hs S
  have hD := measurableSet_gate hs y
  have hAD : Disjoint (free β E t S) (gate β E t y) := disjoint_gate hyS
  have hAB : ∀ z ∈ free β E t S, z.1 ∈ B := fun z hz => hSB hz.1
  set Q := passage h.nonneg E ν hA hD x with hQ
  obtain ⟨h1, h2⟩ := hb Q (excess β B) le_self_add (excess_ne_top β B)
    (fst_passage_le h.nonneg E hA hD hAD x le_self_add)
    (h.snd_passage_le hA hD hAD hAB hx hy fun z hz => hz.1)
  let far : Set (SpinConfiguration N × SpinConfiguration N) :=
    {w | ∃ y ∈ block (obstacle β E t w.1 w.2) x,
      ∃ z ∈ block (obstacle β E t w.1 w.2) x, (l:ℝ) ≤ dist y z}
  let T := toMeasurable Q ({w | ¬ Tame (obstacle β E t w.1 w.2)} ∪ far)
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTle : Q T ≤ excess β B * ENNReal.ofReal (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))) := by
    refine (measure_toMeasurable _).trans_le ((measure_union_le _ _).trans ?_)
    rw [ae_iff.mp h1, zero_add]
    exact h2 x l
  refine le_trans ?_ hTle
  have hone : Measurable (T.indicator fun _ => (1:ℝ≥0∞)) := measurable_const.indicator hT
  rw [← lintegral_one, ← lintegral_indicator_one hT]
  refine (lintegral_passage h.nonneg E hA hD hAD x measurable_const).trans_le ?_
  refine le_trans ?_ (lintegral_passage h.nonneg E hA hD hAD x hone).ge
  refine lintegral_mono_ae ?_
  filter_upwards [hi] with η hη
  by_cases hxA : (x, η) ∈ free β E t S
  swap
  · rw [start, indicator_of_notMem hxA, mul_zero, zero_mul]
    exact zero_le
  gcongr
  have hm : Measurable fun w : State N => T.indicator (fun _ => (1:ℝ≥0∞)) (η, w.2) :=
    hone.comp (measurable_const.prodMk measurable_snd)
  refine green_mono_on (S := trail β E t x η) (measurable_act _ (measurable_const.indicator hD))
    (measurable_act _ (hm.indicator hD)) (act_restrict_mono_on h.nonneg hA
      fun z hz w hw hn => trail_next hβ hz hn hw.2) (fun z hz => ?_) (trail_start hη hxA.2)
  refine act_step_mono_on h.nonneg (measurable_const.indicator hD) (hm.indicator hD)
    fun w hw => ?_
  by_cases hwD : w ∈ gate β E t y
  · rw [indicator_of_mem hwD, indicator_of_mem hwD]
    have h3 := trail_next hβ hz hw hwD.2
    have h4 : (η, w.2) ∈ T := by
      refine subset_toMeasurable _ _ ?_
      by_cases ht : Tame (obstacle β E t η w.2)
      · have h5 := trail_block h3 ht
        exact .inr ⟨x, h5.1, w.1, h5.2, hwD.1 ▸ hl⟩
      · exact .inl ht
    exact (indicator_of_mem h4 (fun _ => (1:ℝ≥0∞))).ge
  · rw [indicator_of_notMem hwD, indicator_of_notMem hwD]

/-- The mean values at the exits through one site. -/
def lost (hβ : 0 ≤ β) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (hs : IsStationary β E t) (S : Finset Site) (x y : Site) (F : State N → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ η, start β E (free β E t S) x η *
    exit hβ E (measurableSet_free hs S) (gate β E t y) F (x, η) ∂(shade E ν).toMeasure

/-- The values at the exits are paid by the square of the probability. -/
theorem Walks.lost_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hb : Blocks β E ν t C c) (hSB : S ⊆ B) (hx : x ∈ B) (hy : y ∈ B) (hyS : y ∉ S) {l : ℕ}
    (hl : (l:ℝ) ≤ dist x y) {F : SpinConfiguration N → ℝ≥0∞} (hF : Measurable F) :
    lost h.nonneg E ν hs S x y (fun w => F w.2) ≤ excess β B *
      (ENNReal.ofReal (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))) ^ (1/2 : ℝ) *
        (∫⁻ η, F η ^ (2:ℝ) ∂(shade E ν).toMeasure) ^ (1/2 : ℝ)) := by
  have hA := measurableSet_free hs S
  have hD := measurableSet_gate hs y
  have hAD : Disjoint (free β E t S) (gate β E t y) := disjoint_gate hyS
  have h1 : lost h.nonneg E ν hs S x y (fun w => F w.2) =
      ∫⁻ w, F w.2 ∂passage h.nonneg E ν hA hD x :=
    (lintegral_passage h.nonneg E hA hD hAD x (hF.comp measurable_snd)).symm
  have h2 : ∫⁻ w, F w.2 ^ (2:ℝ) ∂passage h.nonneg E ν hA hD x ≤
      excess β B * ∫⁻ η, F η ^ (2:ℝ) ∂(shade E ν).toMeasure := by
    rw [← lintegral_map (f := fun η => F η ^ (2:ℝ)) (hF.pow_const _) measurable_snd]
    refine (lintegral_mono' (h.snd_passage_le hA hD hAD (fun z hz => hSB hz.1) hx hy
      fun z hz => hz.1) le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (passage h.nonneg E ν hA hD x)
    Real.HolderConjugate.two_two (f := fun _ => 1) (g := fun w => F w.2)
    aemeasurable_const (hF.comp measurable_snd).aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one] at h3
  rw [h1]
  refine h3.trans ((mul_le_mul' (ENNReal.rpow_le_rpow (h.passage_le hβ hi hs hb hSB hx hy hyS hl)
    (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num))).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have h4 : excess β B ^ (1/2 : ℝ) * excess β B ^ (1/2 : ℝ) = excess β B := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [mul_mul_mul_comm, h4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
