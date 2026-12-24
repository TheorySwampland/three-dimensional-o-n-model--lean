module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Escape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean value at the start of the paths in one finite set. It is paid by the
values on the retained set, the loss in the set and the values at the exits
through the boundary, continuity/road.md section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set ProbabilityTheory
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open Retain (kept IsStationary)
open scoped ENNReal Classical

variable {N : ℕ+} {β t C : ℝ} {E : Axes N} {x y : Site} {z : State N}
  {S B : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration N)} {V : State N → ℝ≥0∞}
  {W r : Site → SpinConfiguration N → ℝ}

theorem act_sum {Z ι : Type*} [MeasurableSpace Z] (κ : Kernel Z Z) (s : Finset ι)
    {F : ι → Z → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) (z : Z) :
    act κ (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, act κ (F i) z :=
  lintegral_finsetSum _ fun i _ => hF i

/-- A jump which leaves the free states ends on the retained set or at a gate. -/
theorem act_leave_le (hβ : 0 ≤ β) (hs : IsStationary β E t) (hV : Measurable V)
    (hSB : ∀ y ∈ S, adjacent y ⊆ B) (hz : z ∈ free β E t S) :
    act (step hβ E) ((free β E t S)ᶜ.indicator V) z ≤
      act (step hβ E) ((held β E t B).indicator V) z +
        ∑ y ∈ B \ S, act (step hβ E) ((gate β E t y).indicator V) z := by
  have h1 := hV.indicator (measurableSet_held hs B)
  have h2 (y : Site) := hV.indicator (measurableSet_gate hs y)
  rw [← act_sum _ _ h2, ← act_add _ h1]
  refine act_step_mono_on hβ (hV.indicator (measurableSet_free hs S).compl)
    (h1.add (Finset.measurable_fun_sum _ fun y _ => h2 y)) fun w ⟨θ, _, _, ha, _⟩ => ?_
  have hB : w.1 ∈ B := hSB _ hz.1 ha
  by_cases hw : w ∈ free β E t S
  · rw [indicator_of_notMem fun h : w ∈ (free β E t S)ᶜ => h hw]
    exact zero_le
  rw [indicator_of_mem (show w ∈ (free β E t S)ᶜ from hw)]
  by_cases hk : w.1 ∈ kept β E t w.2
  · rw [indicator_of_mem (show w ∈ held β E t B from ⟨hB, hk⟩)]
    exact le_self_add
  · have hS : w.1 ∉ S := fun h => hw ⟨h, hk⟩
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => (gate β E t y).indicator V w)
      (fun _ _ => zero_le) (Finset.mem_sdiff.mpr ⟨hB, hS⟩))
    exact (indicator_of_mem (show w ∈ gate β E t w.1 from ⟨rfl, hk⟩) V).ge

theorem lintegral_start (β : ℝ) (E : Axes N) (A : Set (State N)) (x : Site)
    (F : State N → ℝ≥0∞) : ∫⁻ η, ENNReal.ofReal (speed β E x η) * A.indicator F (x, η)
      ∂(shade E ν).toMeasure = ∫⁻ η, start β E A x η * F (x, η) ∂(shade E ν).toMeasure := by
  refine lintegral_congr fun η => ?_
  by_cases h : (x, η) ∈ A
  · simp only [start, indicator_of_mem h, mul_one]
  · simp only [start, indicator_of_notMem h, mul_zero, zero_mul]

theorem Walks.loss_le (h : Walks β E ν) (hs : IsStationary β E t) (hSB : S ⊆ B) (hx : x ∈ B)
    (hr : ∀ y, Measurable (r y)) :
    ∫⁻ η, start β E (free β E t S) x η *
      act (green ((step h.nonneg E).restrict (measurableSet_free hs S))) (loss β E r) (x, η)
        ∂(shade E ν).toMeasure ≤
      toll B * ∑ y ∈ B, ∫⁻ η, ENNReal.ofReal (speed β E y η) * ENNReal.ofReal (r y η)
        ∂(shade E ν).toMeasure := by
  refine (lintegral_mono fun η => mul_le_mul_left (start_le β E _ x η) _).trans ?_
  refine (h.hold_le (measurableSet_free hs S) (fun z hz => hSB hz.1) hx
    (measurable_paid h.nonneg E hr)).trans_eq ?_
  refine congrArg _ (Finset.sum_congr rfl fun y _ => lintegral_congr fun η => ?_)
  rw [speed, mul_comm (magnet β 0 (amplitude E.p η) y), ENNReal.ofReal_mul
    (magnet_nonneg h.nonneg le_rfl (amplitude_nonneg' _ _) y), mul_assoc]

/-- The values on the retained set, the loss, and the values at the gates pay for
the mean value at the start. -/
theorem Walks.scale_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hSB : S ⊆ B) (hadj : ∀ y ∈ S, adjacent y ⊆ B) (hx : x ∈ S)
    (hb : ∀ y ∈ S, Below β E W r y)
    (hW : ∀ y, Measurable (W y)) (hr : ∀ y, Measurable (r y)) (hW0 : ∀ y η, 0 ≤ W y η)
    (hr0 : ∀ y η, 0 ≤ r y η) (hC : ∀ y η, W y η ≤ C) :
    ∫⁻ η, ENNReal.ofReal (speed β E x η) * value W (x, η) ∂(shade E ν).toMeasure ≤
      (2 * excess β B * ∑ y ∈ B, ∫⁻ η, (held β E t B).indicator (value W) (y, η)
          ∂(shade E ν).toMeasure +
        toll B * ∑ y ∈ B, ∫⁻ η, ENNReal.ofReal (speed β E y η) * ENNReal.ofReal (r y η)
          ∂(shade E ν).toMeasure) +
      ∑ y ∈ B \ S, lost h.nonneg E ν hs S x y (value W) := by
  have hA := measurableSet_free hs S
  have hV := measurable_value hW
  have hAB : ∀ z ∈ free β E t S, z.1 ∈ B := fun z hz => hSB hz.1
  let P := step h.nonneg E
  let Q := P.restrict hA
  let H := (held β E t B).indicator (value W)
  have hH : Measurable H := hV.indicator (measurableSet_held hs B)
  have hG (y : Site) : Measurable ((gate β E t y).indicator (value W)) :=
    hV.indicator (measurableSet_gate hs y)
  have hst := measurable_start h.nonneg E hA x
  refine (h.value_le hβ hi hA hAB (hSB hx) (fun z hz => hb _ hz.1) hW hr hW0 hr0 hC).trans ?_
  have h1 : ∫⁻ η, ENNReal.ofReal (speed β E x η) *
      (free β E t S)ᶜ.indicator (value W) (x, η) ∂(shade E ν).toMeasure ≤
        excess β B * ∑ y ∈ B, ∫⁻ η, H (y, η) ∂(shade E ν).toMeasure := by
    refine le_trans ?_ (le_mul_of_one_le_left zero_le le_self_add)
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => ∫⁻ η, H (y, η) ∂(shade E ν).toMeasure)
      (fun _ _ => zero_le) (hSB hx))
    refine lintegral_mono fun η => ?_
    refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
      (speed_le_one β E x η h.nonneg))).trans ?_
    by_cases hk : x ∈ kept β E t η
    · exact (indicator_le_self _ _ _).trans
        (indicator_of_mem (show (x, η) ∈ held β E t B from ⟨hSB hx, hk⟩) _).ge
    · rw [indicator_of_notMem fun h2 : (x, η) ∈ (free β E t S)ᶜ => h2 ⟨hx, hk⟩]
      exact zero_le
  have h2 : ∫⁻ η, ENNReal.ofReal (speed β E x η) * (free β E t S).indicator
      (act (green Q) (leave h.nonneg E (free β E t S) W r)) (x, η) ∂(shade E ν).toMeasure ≤
      ∫⁻ η, start β E (free β E t S) x η * act (green Q) (act P H) (x, η)
          ∂(shade E ν).toMeasure +
        ∑ y ∈ B \ S, lost h.nonneg E ν hs S x y (value W) +
          ∫⁻ η, start β E (free β E t S) x η * act (green Q) (loss β E r) (x, η)
            ∂(shade E ν).toMeasure := by
    have hm {F : State N → ℝ≥0∞} (hF : Measurable F) : Measurable fun η =>
        start β E (free β E t S) x η * act (green Q) F (x, η) :=
      hst.mul (measurable_section (measurable_act _ hF) x)
    have hl := measurable_loss h.nonneg E hr
    have hPH := measurable_act P hH
    have hPG (y : Site) := measurable_act P (hG y)
    have hsum : Measurable fun w => ∑ y ∈ B \ S, act P ((gate β E t y).indicator (value W)) w :=
      Finset.measurable_fun_sum _ fun y _ => hPG y
    rw [lintegral_start]
    refine le_trans (b := ∫⁻ η, start β E (free β E t S) x η * (act (green Q) (act P H) (x, η) +
      ∑ y ∈ B \ S, exit h.nonneg E hA (gate β E t y) (value W) (x, η) +
        act (green Q) (loss β E r) (x, η)) ∂(shade E ν).toMeasure) ?_ (le_of_eq ?_)
    · refine lintegral_mono fun η => ?_
      by_cases hz : (x, η) ∈ free β E t S
      swap
      · simp only [start, indicator_of_notMem hz, mul_zero, zero_mul, le_refl]
      dsimp only
      refine mul_le_mul_right ?_ _
      have h3 : act (green Q) (leave h.nonneg E (free β E t S) W r) (x, η) ≤
          act (green Q) (fun w => (act P H w +
            ∑ y ∈ B \ S, act P ((gate β E t y).indicator (value W)) w) + loss β E r w) (x, η) :=
        green_mono_on (S := free β E t S) (measurable_leave h.nonneg E hA hW hr)
          (measurable_plus (measurable_plus hPH hsum) hl) (act_restrict_mono_on h.nonneg hA fun _ _ w hw _ => hw)
          (fun w hw => add_le_add_left (act_leave_le h.nonneg hs hV hadj hw) _) hz
      refine h3.trans_eq ?_
      rw [act_add _ (measurable_plus hPH hsum), act_add _ hPH, act_sum _ _ hPG]
      rfl
    · simp only [mul_add, Finset.mul_sum]
      have hS : Measurable fun η => ∑ y ∈ B \ S, start β E (free β E t S) x η *
          exit h.nonneg E hA (gate β E t y) (value W) (x, η) :=
        Finset.measurable_fun_sum _ fun y _ => hm (hPG y)
      rw [lintegral_add_left (measurable_plus (hm hPH) hS), lintegral_add_left (hm hPH)]
      exact congrArg (fun X => _ + X + _) (lintegral_finsetSum _ fun y _ => hm (hPG y))
  have h3 : ∫⁻ η, start β E (free β E t S) x η * act (green Q) (act P H) (x, η)
      ∂(shade E ν).toMeasure ≤ excess β B * ∑ y ∈ B, ∫⁻ η, H (y, η) ∂(shade E ν).toMeasure := by
    have h4 := h.exit_le hA (measurableSet_held hs B) hAB (fun z hz => hz.1) (hSB hx) hV
    exact h4
  have h4 := h.loss_le hs hSB (hSB hx) hr
  refine (add_le_add h1 (h2.trans (add_le_add (add_le_add h3 le_rfl) h4))).trans (le_of_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
