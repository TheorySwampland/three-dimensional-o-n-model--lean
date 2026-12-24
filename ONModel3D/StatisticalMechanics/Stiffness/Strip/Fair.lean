module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Inside
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Agent
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Stretch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The environments which are regular near a finite region have a probability close to
one, up to every power of the scale. The representatives are near, the weights and
the potential are small, and the averages of the heights over the tiles are large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Compact (Moderate Nearby)
open Retain (HasRetainedSet obstacle agent)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {V : Site → SpinConfiguration N → ℝ} {m₀ : ℕ → ℝ}

/-- The representatives under the law of the environment. -/
theorem exists_nearby (h : HasRetainedSet β E ν t) : ∃ b B : ℝ, Nearby (shade E ν).toMeasure b B
    fun η x => agent (obstacle β E t η η) x := by
  obtain ⟨C, c, hc, h1⟩ := h.near
  refine ⟨c, C, fun x y => h.stationary.measurable_agent x (measurableSet_singleton y), hc,
    fun x l => (measureReal_mono fun η hη => ?_).trans (h1 x l)⟩
  refine ⟨x, .inl rfl, ?_⟩
  rw [dist_comm]
  exact hη

/-- The weights have all moments. -/
theorem exists_weight_moderate (h : HasRetainedSet β E ν t) : ∃ m : ℕ → ℝ, ∀ e,
    Moderate (shade E ν).toMeasure m fun η => Retain.weight (obstacle β E t η η) e := by
  choose C hC using h.moment
  have h1 (e) (η : SpinConfiguration N) : 0 ≤ Retain.weight (obstacle β E t η η) e :=
    zero_le_one.trans (Retain.one_le_weight _ e)
  have hm (e) := h.stationary.measurable_weight e
  have key (q : ℕ) (e) := Walk.integral_le_of_lintegral (μ := (shade E ν).toMeasure)
    (G := fun η => Retain.weight (obstacle β E t η η) e ^ q) (c := max (C q) 0)
    ((hm e).pow_const q).aestronglyMeasurable (fun η => pow_nonneg (h1 e η) q) (le_max_right _ _)
    ((hC q e).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  refine ⟨fun q => max (C q) 0, fun e => ⟨(hm e).aestronglyMeasurable, fun q => ?_, fun q => ?_⟩⟩
  · simp only [abs_of_nonneg (h1 e _)]
    exact (key q e).1
  · simp only [abs_of_nonneg (h1 e _)]
    exact (key q e).2

/-- The Markov inequality for a function with moments. -/
theorem moderate_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ → ℝ} {f : Ω → ℝ} (h : Moderate μ m f) (q : ℕ) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s < |f ω|} ≤ m q / s ^ q := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => |f ω| ^ q)
    (.of_forall fun ω => by positivity) (h.integrable q) (s ^ q)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) (by positivity))
    (h1.trans (h.le q))
  exact pow_le_pow_left₀ hs.le (le_of_lt hω) q

theorem measurableSet_fair (hβ : 0 ≤ β) (h : HasRetainedSet β E ν t) (hV : ∀ x, Measurable (V x))
    (m : ℝ) (R b : ℕ) (Ω S : Finset Site) :
    MeasurableSet {η | Fair β E t m R b Ω S (fun x => V x η) η} := by
  have e : {η | Fair β E t m R b Ω S (fun x => V x η) η} =
      ((⋂ x ∈ Ω, {η | agent (obstacle β E t η η) x ∈ (move x (box b) : Set Site)}) ∩
        ⋂ x ∈ Ω, ⋂ k, {η | Retain.weight (obstacle β E t η η) (x, k) ≤ b}) ∩
      ((⋂ x ∈ Ω, {η | |V x η| ≤ b}) ∩ ⋂ z ∈ S, {η | m / 2 < level β E ((R:ℤ) • z) R η}) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe]
    exact ⟨fun h => ⟨⟨h.near, h.light⟩, h.small, h.level⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_)
  · exact Finset.measurableSet_biInter _ fun x _ =>
      h.stationary.measurable_agent x (Set.to_countable _).measurableSet
  · exact Finset.measurableSet_biInter _ fun x _ => MeasurableSet.iInter fun k =>
      measurableSet_le (h.stationary.measurable_weight (x, k)) measurable_const
  · exact Finset.measurableSet_biInter _ fun x _ => measurableSet_le (hV x).abs measurable_const
  · exact Finset.measurableSet_biInter _ fun z _ =>
      measurableSet_lt measurable_const (measurable_level hβ E _ R)

/-- The probability of the exceptional environments. -/
theorem exists_fair (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (h : HasRetainedSet β E ν t)
    (m₀ : ℕ → ℝ) (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Site → SpinConfiguration N → ℝ,
      (∀ x, Moderate (shade E ν).toMeasure m₀ (V x)) → ∀ (R b : ℕ) (Ω S : Finset Site), 1 ≤ R → 1 ≤ b →
        (shade E ν).toMeasure.real {η | ¬ Fair β E t ⟪E.p, magnetization ν⟫_ℝ R b Ω S (fun x => V x η) η} ≤
          C * (Ω.card / (b:ℝ) ^ q + S.card / (R:ℝ) ^ q) := by
  obtain ⟨c, B, hn⟩ := exists_nearby h
  obtain ⟨mW, hW⟩ := exists_weight_moderate h
  obtain ⟨C₁, hC₁, h1⟩ := exists_low_level hβ hν ha q
  obtain ⟨K, hK, h2⟩ := Retain.exists_stretch_pow hn.rate q
  let μ := (shade E ν).toMeasure
  have hB : 0 ≤ B := by
    have h3 := measureReal_nonneg.trans (hn.tail 0 0)
    exact nonneg_of_mul_nonneg_left h3 (Real.exp_pos _)
  have hW0 : 0 ≤ mW q := (hW (0, 0)).nonneg q
  let C := B * K + 3 * mW q + max (m₀ q) 0
  have hC : 0 ≤ C := by positivity
  refine ⟨C + C₁, by positivity, fun V hV R b Ω S hR hb => ?_⟩
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let m := ⟪E.p, magnetization ν⟫_ℝ
  let A (x : Site) : Set (SpinConfiguration N) :=
    ({η | ((b + 1 : ℕ):ℝ) ≤ dist (agent (obstacle β E t η η) x) x} ∪
      ⋃ k ∈ (Finset.univ : Finset (Fin 3)), {η | (b:ℝ) < |Retain.weight (obstacle β E t η η) (x, k)|}) ∪
        {η | (b:ℝ) < |V x η|}
  let L (z : Site) : Set (SpinConfiguration N) := {η | level β E ((R:ℤ) • z) R η ≤ m / 2}
  have hsub : {η | ¬ Fair β E t m R b Ω S (fun x => V x η) η} ⊆ (⋃ x ∈ Ω, A x) ∪ ⋃ z ∈ S, L z := by
    intro η hη
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨g1, g2⟩ := hnot
    refine hη ⟨fun x hx => ?_, fun x hx k => ?_, fun x hx => ?_, fun z hz => ?_⟩
    · have g3 := g1 x hx
      simp only [A, Set.mem_union, not_or] at g3
      have g4 : ¬ ((b + 1 : ℕ):ℝ) ≤ dist (agent (obstacle β E t η η) x) x := g3.1.1
      rw [Scalar.mem_cell_iff]
      obtain ⟨l, hl⟩ := Compact.dist_eq_natCast (agent (obstacle β E t η η) x) x
      rw [hl] at g4 ⊢
      have g5 : ¬ b + 1 ≤ l := fun h => g4 (by exact_mod_cast h)
      exact_mod_cast (by omega : l ≤ b)
    · have g3 := g1 x hx
      simp only [A, Set.mem_union, not_or, Set.mem_iUnion, not_exists] at g3
      have g4 : ¬ (b:ℝ) < |Retain.weight (obstacle β E t η η) (x, k)| := g3.1.2 k (Finset.mem_univ k)
      exact (le_abs_self _).trans (not_lt.mp g4)
    · have g3 := g1 x hx
      simp only [A, Set.mem_union, not_or] at g3
      exact not_lt.mp g3.2
    · exact not_le.mp (g2 z hz)
  have hA (x : Site) : μ.real (A x) ≤ C / (b:ℝ) ^ q := by
    have g1 : μ.real {η | ((b + 1 : ℕ):ℝ) ≤ dist (agent (obstacle β E t η η) x) x} ≤ B * K / (b:ℝ) ^ q := by
      refine (hn.tail x (b + 1)).trans ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB
      rw [le_div_iff₀ (by positivity)]
      have g2 := h2 ((b + 1 : ℕ):ℝ) (Nat.cast_nonneg _)
      have g3 : Retain.stretch (c / 2) ((b + 1 : ℕ):ℝ) ≤ 1 :=
        Retain.stretch_le_one (half_pos hn.rate).le (Nat.cast_nonneg _)
      have g4 : (b:ℝ) ^ q ≤ ((b + 1 : ℕ):ℝ) ^ q := pow_le_pow_left₀ hb0.le (by push_cast; linarith) q
      calc _ ≤ Retain.stretch c ((b + 1 : ℕ):ℝ) * ((b + 1 : ℕ):ℝ) ^ q :=
            mul_le_mul_of_nonneg_left g4 (Retain.stretch_pos _ _).le
        _ = ((b + 1 : ℕ):ℝ) ^ q * Retain.stretch c ((b + 1 : ℕ):ℝ) := mul_comm _ _
        _ ≤ K * Retain.stretch (c / 2) ((b + 1 : ℕ):ℝ) := g2
        _ ≤ K := mul_le_of_le_one_right (by linarith) g3
    have g2 : μ.real (⋃ k ∈ (Finset.univ : Finset (Fin 3)),
        {η | (b:ℝ) < |Retain.weight (obstacle β E t η η) (x, k)|}) ≤ 3 * mW q / (b:ℝ) ^ q := by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        moderate_tail (hW (x, k)) q hb0).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have g3 : μ.real {η | (b:ℝ) < |V x η|} ≤ max (m₀ q) 0 / (b:ℝ) ^ q :=
      (moderate_tail (hV x) q hb0).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    refine (measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add g1 g2)) g3).trans_eq ?_)
    simp only [C]
    ring
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have g1 : μ.real (⋃ x ∈ Ω, A x) ≤ Ω.card * (C / (b:ℝ) ^ q) :=
    (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => hA x).trans_eq
      (nsmul_eq_mul _ _))
  have g2 : μ.real (⋃ z ∈ S, L z) ≤ S.card * (C₁ / (R:ℝ) ^ q) :=
    (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun z _ =>
      h1 R hR ((R:ℤ) • z)).trans_eq (nsmul_eq_mul _ _))
  refine (add_le_add g1 g2).trans ?_
  have g3 : 0 ≤ (Ω.card : ℝ) / (b:ℝ) ^ q := by positivity
  have g4 : 0 ≤ (S.card : ℝ) / (R:ℝ) ^ q := by positivity
  have g5 : Ω.card * (C / (b:ℝ) ^ q) = C * (Ω.card / (b:ℝ) ^ q) := by ring
  have g6 : S.card * (C₁ / (R:ℝ) ^ q) = C₁ * (S.card / (R:ℝ) ^ q) := by ring
  rw [g5, g6]
  linarith [mul_nonneg hC₁ g3, mul_nonneg hC g4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
