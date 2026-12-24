module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Scale
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The paths which stop at the retained set, in growing boxes. A larger box adds the
paths which leave the smaller one, and these are rare. A higher power of the
values on the retained set and of the loss pays for all boxes,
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

variable {N : ℕ+} {β t C c ρ : ℝ} {E : Axes N} {x y : Site} {z : State N}
  {S S' B : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration N)} {V : State N → ℝ≥0∞}
  {R : State N → ℝ≥0∞} {τ : ℝ≥0∞}

/-- Below a threshold or paid by a higher power. -/
theorem le_add_rpow (hτ : τ ≠ 0) (hτ' : τ ≠ ∞) (hρ : 1 < ρ) (v : ℝ≥0∞) :
    v ≤ τ + τ ^ (1 - ρ) * v ^ ρ := by
  rcases le_or_gt v τ with h | h
  · exact h.trans le_self_add
  refine le_trans ?_ le_add_self
  rcases eq_or_ne v ∞ with rfl | hv
  · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top (ENNReal.rpow_pos
      (pos_iff_ne_zero.mpr hτ) hτ').ne']
  have h0 : v ≠ 0 := (zero_le.trans_lt h).ne'
  calc v = v ^ (1 - ρ) * v ^ ρ := by
        rw [← ENNReal.rpow_add _ _ h0 hv, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        rw [show 1 - ρ = -(ρ - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h.le (by linarith))

/-- The retained states. -/
def home (β : ℝ) (E : Axes N) (t : ℝ) : Set (State N) := {z | z.1 ∈ kept β E t z.2}

theorem measurableSet_home (h : IsStationary β E t) : MeasurableSet (home β E t) :=
  measurableSet_state fun x => h.measurable_kept x

theorem disjoint_home (S : Finset Site) : Disjoint (free β E t S) (home β E t) :=
  disjoint_left.mpr fun _ h1 h2 => h1.2 h2

/-- The loss of a rate on states during one stay. -/
def spend (β : ℝ) (E : Axes N) (R : State N → ℝ≥0∞) : State N → ℝ≥0∞ :=
  act (hold β E) fun w => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) * R w

theorem measurable_spent (hβ : 0 ≤ β) (E : Axes N) (hR : Measurable R) :
    Measurable fun w : State N => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) * R w :=
  (measurable_state fun y => (measurable_magnet' hβ (Local.axisP E) y).ennreal_ofReal).mul hR

/-- The value at the retained set after one step and the loss. -/
def gather (hβ : 0 ≤ β) (E : Axes N) (t : ℝ) (V R : State N → ℝ≥0∞) (z : State N) : ℝ≥0∞ :=
  act (step hβ E) ((home β E t).indicator V) z + spend β E R z

section Gather

variable (hβ : 0 ≤ β) (hs : IsStationary β E t) (hV : Measurable V) (hR : Measurable R)
include hs hV hR

theorem measurable_gather : Measurable (gather hβ E t V R) :=
  measurable_plus (measurable_act _ (hV.indicator (measurableSet_home hs)))
    (measurable_act _ (measurable_spent hβ E hR))

theorem gather_le (hτ : τ ≠ 0) (hτ' : τ ≠ ∞) (hρ : 1 < ρ) (z : State N) :
    gather hβ E t V R z ≤ τ * gather hβ E t (fun _ => 1) (fun _ => 1) z +
      τ ^ (1 - ρ) * gather hβ E t (fun w => V w ^ ρ) (fun w => R w ^ ρ) z := by
  have hH := measurableSet_home hs
  have h1 : Measurable ((home β E t).indicator fun _ : State N => (1:ℝ≥0∞)) :=
    measurable_const.indicator hH
  have h2 : Measurable ((home β E t).indicator fun w => V w ^ ρ) :=
    (hV.pow_const ρ).indicator hH
  have h3 := measurable_spent hβ E (R := fun _ => 1) measurable_const
  have h4 := measurable_spent hβ E (hR.pow_const ρ)
  simp only [gather, spend]
  have h5 : act (step hβ E) ((home β E t).indicator V) z ≤
      τ * act (step hβ E) ((home β E t).indicator fun _ => 1) z +
        τ ^ (1 - ρ) * act (step hβ E) ((home β E t).indicator fun w => V w ^ ρ) z := by
    rw [← act_const_mul _ _ h1, ← act_const_mul _ _ h2, ← act_add _ (h1.const_mul τ)]
    refine act_mono _ (fun w => ?_) z
    by_cases hw : w ∈ home β E t
    · simp only [indicator_of_mem hw, mul_one]
      exact le_add_rpow hτ hτ' hρ _
    · simp only [indicator_of_notMem hw, mul_zero, add_zero, le_refl]
  have h6 : act (hold β E) (fun w => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) * R w) z ≤
      τ * act (hold β E) (fun w => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) * 1) z +
        τ ^ (1 - ρ) * act (hold β E) (fun w =>
          ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) * R w ^ ρ) z := by
    rw [← act_const_mul _ _ h3, ← act_const_mul _ _ h4, ← act_add _ (h3.const_mul τ)]
    refine act_mono _ (fun w => ?_) z
    refine (mul_le_mul_right (le_add_rpow hτ hτ' hρ (R w)) _).trans (le_of_eq ?_)
    ring
  refine (add_le_add h5 h6).trans (le_of_eq ?_)
  ring

end Gather

/-- The paths in S and their time. -/
def span (S : Finset Site) : ℝ≥0∞ := 1 + ENNReal.ofReal (S.card * (Real.pi / 2))

/-- A path has at most one arrival, and its time is bounded by the angles. -/
theorem act_gather_one_le (hβ : 0 ≤ β) (hs : IsStationary β E t) (hz : z.1 ∈ S) :
    act (green ((step hβ E).restrict (measurableSet_free hs S)))
      (gather hβ E t (fun _ => 1) (fun _ => 1)) z ≤ span S := by
  have hA := measurableSet_free hs S
  have hH := measurableSet_home hs
  have h1 : Measurable (act (step hβ E) ((home β E t).indicator fun _ : State N => (1:ℝ≥0∞))) :=
    measurable_act _ (measurable_const.indicator hH)
  have h2 := measurable_act (hold β E) (measurable_spent hβ E (R := fun _ => 1) measurable_const)
  have he : gather hβ E t (fun _ => 1) (fun _ => 1) = fun z =>
      act (step hβ E) ((home β E t).indicator fun _ => 1) z + spend β E (fun _ => 1) z := rfl
  rw [he, act_add _ h1]
  refine add_le_add (exit_one_le hβ E hA hH (disjoint_home S) z) ?_
  have hG : Measurable fun w : State N => ENNReal.ofReal (allowance E S w.2) :=
    (measurable_allowance E S).ennreal_ofReal.comp measurable_snd
  refine (green_le_of_super (S := {w : State N | w.1 ∈ S}) h2 hG (fun w hw => ?_)
    (fun w _ H K _ _ h => ?_) hz).trans (ENNReal.ofReal_le_ofReal (allowance_le E S _))
  · refine le_trans ?_ (lintegral_time_le hβ E hw w.2)
    have h3 : Measurable fun v : State N => ENNReal.ofReal (allowance E S v.2) *
        ∑ y ∈ adjacent v.1, toss β E v.1 y v.2 := hG.mul (measurable_tosses hβ E)
    have h4 : Measurable fun v : State N =>
        ENNReal.ofReal (magnet β 0 (amplitude E.p v.2) v.1) :=
      measurable_state fun y => (measurable_magnet' hβ (Local.axisP E) y).ennreal_ofReal
    rw [lintegral_add_left h4]
    refine add_le_add (le_of_eq (lintegral_congr fun v => mul_one _)) ?_
    rw [act_restrict]
    refine (act_mono _ (fun v => indicator_le_self _ _ _) w).trans (le_of_eq ?_)
    rw [act_step hβ E hG]
    refine lintegral_congr fun v => ?_
    dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  · rw [act_restrict, act_restrict]
    refine act_mono _ (fun v => ?_) w
    by_cases hv : v ∈ free β E t S
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      exact h v hv.1
    · rw [indicator_of_notMem hv, indicator_of_notMem hv]

/-- The mean of a function at the visits of the paths from x in S. -/
def tour (hβ : 0 ≤ β) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (hs : IsStationary β E t) (S : Finset Site) (x : Site) (F : State N → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ η, start β E (free β E t S) x η *
    act (green ((step hβ E).restrict (measurableSet_free hs S))) F (x, η) ∂(shade E ν).toMeasure

/-- The larger set adds the paths which leave the smaller one. -/
theorem tour_split (hβ : 0 ≤ β) (hs : IsStationary β E t) (hS : S ⊆ S') (hx : x ∈ S)
    {F : State N → ℝ≥0∞} (hF : Measurable F) : tour hβ E ν hs S' x F = tour hβ E ν hs S x F +
      ∑ y ∈ S' \ S, lost hβ E ν hs S x y
        (act (green ((step hβ E).restrict (measurableSet_free hs S'))) F) := by
  have hA := measurableSet_free hs S
  have hA' := measurableSet_free hs S'
  set G := act (green ((step hβ E).restrict hA')) F with hG
  have hGm : Measurable G := measurable_act _ hF
  have hg (y : Site) : Measurable (act (step hβ E) ((gate β E t y).indicator G)) :=
    measurable_act _ (hGm.indicator (measurableSet_gate hs y))
  have hsub : free β E t S ⊆ free β E t S' := fun z hz => ⟨hS hz.1, hz.2⟩
  have hd : (free β E t S' \ free β E t S).indicator G =
      fun w => ∑ y ∈ S' \ S, (gate β E t y).indicator G w := by
    funext w
    by_cases hw : w ∈ free β E t S' \ free β E t S
    · have h1 : w.1 ∈ S' \ S := Finset.mem_sdiff.mpr ⟨hw.1.1, fun h => hw.2 ⟨h, hw.1.2⟩⟩
      rw [indicator_of_mem hw, Finset.sum_eq_single_of_mem w.1 h1 fun y _ hy =>
        indicator_of_notMem (fun h : w ∈ gate β E t y => hy h.1.symm) _]
      exact (indicator_of_mem (show w ∈ gate β E t w.1 from ⟨rfl, hw.1.2⟩) G).symm
    · rw [indicator_of_notMem hw]
      refine (Finset.sum_eq_zero fun y hy => indicator_of_notMem (fun h => hw ?_) _).symm
      have h1 := Finset.mem_sdiff.mp hy
      exact ⟨⟨h.1 ▸ h1.1, h.2⟩, fun h2 => h1.2 (h.1 ▸ h2.1)⟩
  have hst := measurable_start hβ E hA x
  have he (η : SpinConfiguration N) : start β E (free β E t S') x η =
      start β E (free β E t S) x η := by
    rw [start, start]
    refine congrArg _ ?_
    by_cases hk : x ∈ kept β E t η
    · rw [indicator_of_notMem fun h : (x, η) ∈ free β E t S' => h.2 hk,
        indicator_of_notMem fun h : (x, η) ∈ free β E t S => h.2 hk]
    · rw [indicator_of_mem (show (x, η) ∈ free β E t S' from ⟨hS hx, hk⟩),
        indicator_of_mem (show (x, η) ∈ free β E t S from ⟨hx, hk⟩)]
  have hm : Measurable fun η => start β E (free β E t S) x η *
      act (green ((step hβ E).restrict hA)) F (x, η) :=
    hst.mul (measurable_section (measurable_act _ hF) x)
  have hm' (y : Site) : Measurable fun η => start β E (free β E t S) x η *
      exit hβ E hA (gate β E t y) G (x, η) :=
    hst.mul (measurable_section (measurable_act _ (hg y)) x)
  have hsum : ∑ y ∈ S' \ S, lost hβ E ν hs S x y G = ∫⁻ η, ∑ y ∈ S' \ S,
      start β E (free β E t S) x η * exit hβ E hA (gate β E t y) G (x, η)
        ∂(shade E ν).toMeasure := (lintegral_finsetSum _ fun y _ => hm' y).symm
  rw [hsum, tour, tour, ← lintegral_add_left hm]
  refine lintegral_congr fun η => ?_
  rw [he, act_green_split (step hβ E) hA hA' hsub hF, ← hG, hd, ← Finset.mul_sum, ← mul_add]
  refine congrArg _ ?_
  have h1 (w : State N) : act (step hβ E) (fun w => ∑ y ∈ S' \ S,
      (gate β E t y).indicator G w) w = ∑ y ∈ S' \ S,
        act (step hβ E) ((gate β E t y).indicator G) w :=
    act_sum _ _ (fun y => hGm.indicator (measurableSet_gate hs y)) w
  simp only [h1]
  rw [act_add _ hF, act_sum _ _ hg]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
