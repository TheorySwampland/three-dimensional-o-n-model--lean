module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Tower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One step from a box to the next one. The paths which leave the smaller box pay
with their small probability, or with a higher power of the values,
continuity/scalar-variance/potential.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set ProbabilityTheory
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open Retain (kept IsStationary)
open scoped ENNReal Classical

variable {N : ℕ+} {β t C c ρ K : ℝ} {E : Axes N} {x y : Site}
  {S B : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration N)} {V F G : State N → ℝ≥0∞}
  {R : State N → ℝ≥0∞} {τ a b : ℝ≥0∞} {W r : Site → SpinConfiguration N → ℝ}

theorem lost_mono (hβ : 0 ≤ β) (hs : IsStationary β E t) (S : Finset Site) (x : Site)
    (h : ∀ w ∈ gate β E t y, F w ≤ G w) :
    lost hβ E ν hs S x y F ≤ lost hβ E ν hs S x y G := by
  refine lintegral_mono fun η => mul_le_mul_right (act_mono _ (act_mono _ fun w => ?_) _) _
  by_cases hw : w ∈ gate β E t y
  · rw [indicator_of_mem hw, indicator_of_mem hw]
    exact h w hw
  · rw [indicator_of_notMem hw, indicator_of_notMem hw]

theorem measurable_lost (hβ : 0 ≤ β) (hs : IsStationary β E t) (S : Finset Site) (x y : Site)
    (hF : Measurable F) : Measurable fun η => start β E (free β E t S) x η *
      exit hβ E (measurableSet_free hs S) (gate β E t y) F (x, η) :=
  (measurable_start hβ E (measurableSet_free hs S) x).mul (measurable_section
    (measurable_act _ (measurable_act _ (hF.indicator (measurableSet_gate hs y)))) x)

theorem lost_linear (hβ : 0 ≤ β) (hs : IsStationary β E t) (S : Finset Site) (x y : Site)
    (hF : Measurable F) (a b : ℝ≥0∞) : lost hβ E ν hs S x y (fun w => a * 1 + b * F w) =
      a * lost hβ E ν hs S x y (fun _ => 1) + b * lost hβ E ν hs S x y F := by
  have hD := measurableSet_gate hs y
  have h1 : Measurable ((gate β E t y).indicator fun _ : State N => (1:ℝ≥0∞)) :=
    measurable_const.indicator hD
  have h2 := hF.indicator hD
  have he : (gate β E t y).indicator (fun w => a * 1 + b * F w) = fun w =>
      a * (gate β E t y).indicator (fun _ => 1) w + b * (gate β E t y).indicator F w := by
    funext w
    by_cases hw : w ∈ gate β E t y
    · simp only [indicator_of_mem hw]
    · simp only [indicator_of_notMem hw, mul_zero, add_zero]
  have h3 : act (step hβ E) (fun w => a * (gate β E t y).indicator (fun _ => 1) w +
      b * (gate β E t y).indicator F w) = fun w =>
        a * act (step hβ E) ((gate β E t y).indicator fun _ => 1) w +
          b * act (step hβ E) ((gate β E t y).indicator F) w := funext fun w => by
    rw [act_add _ (h1.const_mul a), act_const_mul _ _ h1, act_const_mul _ _ h2]
  have h4 := measurable_act (step hβ E) h1
  have h5 := measurable_act (step hβ E) h2
  have hm (c : ℝ≥0∞) {H : State N → ℝ≥0∞} (hH : Measurable H) : Measurable fun η =>
      c * (start β E (free β E t S) x η * exit hβ E (measurableSet_free hs S)
        (gate β E t y) H (x, η)) := (measurable_lost hβ hs S x y hH).const_mul c
  rw [lost, lost, lost, ← lintegral_const_mul _ (measurable_lost hβ hs S x y measurable_const),
    ← lintegral_const_mul _ (measurable_lost hβ hs S x y hF),
    ← lintegral_add_left (hm a measurable_const)]
  refine lintegral_congr fun η => ?_
  simp only [exit, he, h3]
  rw [act_add _ (h4.const_mul a), act_const_mul _ _ h4, act_const_mul _ _ h5]
  ring

/-- The probability of an exit through a distant site. -/
theorem Walks.lost_one_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hb : Blocks β E ν t C c) (hSB : S ⊆ B) (hx : x ∈ B) (hy : y ∈ B) (hyS : y ∉ S) {l : ℕ}
    (hl : (l:ℝ) ≤ dist x y) : lost h.nonneg E ν hs S x y (fun _ => 1) ≤
      excess β B * ENNReal.ofReal (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))) := by
  refine le_trans (le_of_eq ?_) (h.passage_le hβ hi hs hb hSB hx hy hyS hl)
  rw [← lintegral_one]
  exact (lintegral_passage h.nonneg E (measurableSet_free hs S) (measurableSet_gate hs y)
    (disjoint_gate hyS) x measurable_const).symm

/-- The expected values at the visits in one set. -/
theorem Walks.tour_le (h : Walks β E ν) (hs : IsStationary β E t) (hSB : S ⊆ B)
    (hadj : ∀ y ∈ S, adjacent y ⊆ B) (hx : x ∈ S) (hV : Measurable V) (hR : Measurable R) :
    tour h.nonneg E ν hs S x (gather h.nonneg E t V R) ≤
      excess β B * ∑ y ∈ B, ∫⁻ η, (home β E t).indicator V (y, η) ∂(shade E ν).toMeasure +
        toll B * ∑ y ∈ B, ∫⁻ η, ENNReal.ofReal (speed β E y η) * R (y, η)
          ∂(shade E ν).toMeasure := by
  have hA := measurableSet_free hs S
  have hAB : ∀ z ∈ free β E t S, z.1 ∈ B := fun z hz => hSB hz.1
  have hD := measurableSet_held hs B
  have hst := measurable_start h.nonneg E hA x
  have h1 : Measurable (act (step h.nonneg E) ((held β E t B).indicator V)) :=
    measurable_act _ (hV.indicator hD)
  have h2 : Measurable (spend β E R) := measurable_act _ (measurable_spent h.nonneg E hR)
  have h3 : tour h.nonneg E ν hs S x (gather h.nonneg E t V R) ≤
      ∫⁻ η, start β E (free β E t S) x η * exit h.nonneg E hA (held β E t B) V (x, η)
          ∂(shade E ν).toMeasure +
        ∫⁻ η, start β E (free β E t S) x η * act (green ((step h.nonneg E).restrict hA))
          (spend β E R) (x, η) ∂(shade E ν).toMeasure := by
    have hm : Measurable fun η => start β E (free β E t S) x η *
        exit h.nonneg E hA (held β E t B) V (x, η) :=
      hst.mul (measurable_section (measurable_act _ h1) x)
    rw [← lintegral_add_left hm]
    refine lintegral_mono fun η => ?_
    by_cases hz : (x, η) ∈ free β E t S
    swap
    · simp only [start, indicator_of_notMem hz, mul_zero, zero_mul, le_refl, add_zero]
    dsimp only
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    rw [exit, ← act_add _ h1]
    refine green_mono_on (S := free β E t S) (measurable_gather h.nonneg hs hV hR)
      (measurable_plus h1 h2) (act_restrict_mono_on h.nonneg hA fun _ _ w hw _ => hw)
        (fun w hw => add_le_add (act_step_mono_on h.nonneg
          (hV.indicator (measurableSet_home hs)) (hV.indicator hD) ?_) le_rfl) hz
    rintro v ⟨θ, _, _, ha, _⟩
    by_cases hk : v ∈ home β E t
    · rw [indicator_of_mem hk, indicator_of_mem (show v ∈ held β E t B from ⟨hadj _ hw.1 ha, hk⟩)]
    · rw [indicator_of_notMem hk]
      exact zero_le
  refine h3.trans (add_le_add ?_ ?_)
  · refine (h.exit_le hA hD hAB (fun z hz => hz.1) (hSB hx) hV).trans ?_
    refine mul_le_mul_right (Finset.sum_le_sum fun y _ => lintegral_mono fun η => ?_) _
    exact indicator_le_indicator_of_subset
      (show held β E t B ⊆ home β E t from fun z hz => hz.2) (fun _ => zero_le) _
  · refine (lintegral_mono fun η => mul_le_mul_left (start_le β E _ x η) _).trans ?_
    refine (h.hold_le hA hAB (hSB hx) (measurable_spent h.nonneg E hR)).trans_eq ?_
    refine congrArg _ (Finset.sum_congr rfl fun y _ => lintegral_congr fun η => ?_)
    rw [speed, mul_comm (magnet β 0 (amplitude E.p η) y), ENNReal.ofReal_mul
      (magnet_nonneg h.nonneg le_rfl (amplitude_nonneg' _ _) y), mul_assoc]

/-- The values at the visits are paid by the number of the visits and a higher power. -/
theorem green_gather_le (hβ : 0 ≤ β) (hs : IsStationary β E t) (hV : Measurable V)
    (hR : Measurable R) (hτ : τ ≠ 0) (hτ' : τ ≠ ∞) (hρ : 1 < ρ) {z : State N} (hz : z.1 ∈ S) :
    act (green ((step hβ E).restrict (measurableSet_free hs S))) (gather hβ E t V R) z ≤
      τ * span S * 1 + τ ^ (1 - ρ) * act (green ((step hβ E).restrict (measurableSet_free hs S)))
        (gather hβ E t (fun w => V w ^ ρ) fun w => R w ^ ρ) z := by
  have h1 : Measurable (gather hβ E t (fun _ => 1) fun _ => 1) :=
    measurable_gather hβ hs measurable_const measurable_const
  have h2 := measurable_gather hβ hs (hV.pow_const ρ) (hR.pow_const ρ)
  refine (act_mono _ (gather_le hβ hs hV hR hτ hτ' hρ) z).trans ?_
  rw [act_add _ (h1.const_mul τ), act_const_mul _ _ h1, act_const_mul _ _ h2, mul_one]
  exact add_le_add (mul_le_mul_right (act_gather_one_le hβ hs hz) _) le_rfl

/-- One step from a box to the next one. -/
theorem Walks.tour_step (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hb : Blocks β E ν t C c) (hSB : S ⊆ B) (hx : x ∈ S) {l : ℕ}
    (hl : ∀ y ∈ B, y ∉ S → (l:ℝ) ≤ dist x y) (hV : Measurable V) (hR : Measurable R)
    (hτ : τ ≠ 0) (hτ' : τ ≠ ∞) (hρ : 1 < ρ) :
    tour h.nonneg E ν hs B x (gather h.nonneg E t V R) ≤
      tour h.nonneg E ν hs S x (gather h.nonneg E t V R) + (τ * span B * (B.card *
        (excess β B * ENNReal.ofReal (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))))) +
          τ ^ (1 - ρ) * tour h.nonneg E ν hs B x
            (gather h.nonneg E t (fun w => V w ^ ρ) fun w => R w ^ ρ)) := by
  have hY := measurable_gather h.nonneg hs hV hR
  have hYρ := measurable_gather h.nonneg hs (hV.pow_const ρ) (hR.pow_const ρ)
  rw [tour_split h.nonneg hs hSB hx hY]
  refine add_le_add le_rfl ?_
  have hG := measurable_act (green ((step h.nonneg E).restrict (measurableSet_free hs B))) hYρ
  have h1 (y : Site) (hy : y ∈ B \ S) := (lost_mono (ν := ν) h.nonneg hs S x
    (fun w (hw : w ∈ gate β E t y) => green_gather_le h.nonneg hs hV hR hτ hτ' hρ
      (hw.1 ▸ (Finset.mem_sdiff.mp hy).1 : w.1 ∈ B))).trans_eq (lost_linear h.nonneg hs S x y hG _ _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
  · refine (Finset.sum_le_card_nsmul _ _ _ fun y hy => h.lost_one_le hβ hi hs hb hSB (hSB hx)
      (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2
        (hl y (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) _
  · rw [tour_split h.nonneg hs hSB hx hYρ]
    exact le_add_self

/-- The mean value at the start in terms of the paths in one box. -/
theorem Walks.value_le_tour (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hSB : S ⊆ B) (hadj : ∀ y ∈ S, adjacent y ⊆ B) (hx : x ∈ S)
    (hb : ∀ y ∈ S, Below β E W r y) (hW : ∀ y, Measurable (W y)) (hr : ∀ y, Measurable (r y))
    (hW0 : ∀ y η, 0 ≤ W y η) (hr0 : ∀ y η, 0 ≤ r y η) (hK : ∀ y η, W y η ≤ K) :
    ∫⁻ η, ENNReal.ofReal (speed β E x η) * value W (x, η) ∂(shade E ν).toMeasure ≤
      ∫⁻ η, (home β E t).indicator (value W) (x, η) ∂(shade E ν).toMeasure +
        (tour h.nonneg E ν hs S x (gather h.nonneg E t (value W) (value r)) +
          ∑ y ∈ B \ S, lost h.nonneg E ν hs S x y (value W)) := by
  have hA := measurableSet_free hs S
  have hV := measurable_value hW
  have hG (y : Site) : Measurable ((gate β E t y).indicator (value W)) :=
    hV.indicator (measurableSet_gate hs y)
  have hY := measurable_gather h.nonneg hs hV (measurable_value hr)
  refine (h.value_le hβ hi hA (fun z hz => hSB hz.1) (hSB hx) (fun z hz => hb _ hz.1) hW hr hW0
    hr0 hK).trans (add_le_add ?_ ?_)
  · refine lintegral_mono fun η => ?_
    refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
      (speed_le_one β E x η h.nonneg))).trans ?_
    by_cases hk : x ∈ kept β E t η
    · exact (indicator_le_self _ _ _).trans
        (indicator_of_mem (show (x, η) ∈ home β E t from hk) _).ge
    · rw [indicator_of_notMem fun h2 : (x, η) ∈ (free β E t S)ᶜ => h2 ⟨hx, hk⟩]
      exact zero_le
  · have hPG (y : Site) := measurable_act (step h.nonneg E) (hG y)
    have hsum : Measurable fun w =>
        ∑ y ∈ B \ S, act (step h.nonneg E) ((gate β E t y).indicator (value W)) w :=
      Finset.measurable_fun_sum _ fun y _ => hPG y
    have hm : Measurable fun η => start β E (free β E t S) x η * act
        (green ((step h.nonneg E).restrict hA)) (gather h.nonneg E t (value W) (value r)) (x, η) :=
      (measurable_start h.nonneg E hA x).mul (measurable_section (measurable_act _ hY) x)
    have he : ∑ y ∈ B \ S, lost h.nonneg E ν hs S x y (value W) = ∫⁻ η, ∑ y ∈ B \ S,
        start β E (free β E t S) x η * exit h.nonneg E hA (gate β E t y) (value W) (x, η)
          ∂(shade E ν).toMeasure :=
      (lintegral_finsetSum _ fun y _ => measurable_lost h.nonneg hs S x y hV).symm
    rw [he, tour, ← lintegral_add_left hm, lintegral_start]
    refine lintegral_mono fun η => ?_
    by_cases hz : (x, η) ∈ free β E t S
    swap
    · simp only [start, indicator_of_notMem hz, mul_zero, zero_mul, le_refl,
        Finset.sum_const_zero, add_zero]
    dsimp only
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_right ?_ _
    have h3 := green_mono_on (Q := (step h.nonneg E).restrict hA) (S := free β E t S)
      (measurable_leave h.nonneg E hA hW hr)
      (measurable_plus hY hsum) (act_restrict_mono_on (E := E) h.nonneg hA
        fun _ _ w hw _ => hw) (fun w hw => ?_) hz
    · refine h3.trans_eq ?_
      rw [act_add _ hY, act_sum _ _ hPG]
      rfl
    · have h4 := act_leave_le h.nonneg hs hV hadj hw
      have h5 : act (step h.nonneg E) ((held β E t B).indicator (value W)) w ≤
          act (step h.nonneg E) ((home β E t).indicator (value W)) w := act_mono _
        (indicator_le_indicator_of_subset
      (show held β E t B ⊆ home β E t from fun z hz => hz.2) (fun _ => zero_le)) w
      refine (add_le_add_left (h4.trans (add_le_add_left h5 _)) _).trans (le_of_eq ?_)
      change _ + _ + loss β E r w = act _ _ w + loss β E r w + _
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
