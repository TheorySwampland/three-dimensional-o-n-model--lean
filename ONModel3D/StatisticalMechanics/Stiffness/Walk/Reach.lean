module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Persist
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Visit
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Count

/-! The states which one stay and one jump can reach. Two functions which are ordered
on these states have ordered means, and the paths which start in an inner
environment stay in inner environments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set ProbabilityTheory
open Color
open Mark (Axes)
open Directional (adjacent)
open scoped ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {z w : State N} {H K : State N → ℝ≥0∞}
  {A S : Set (State N)}

/-- The states after one stay and one jump. -/
def Next (E : Axes N) (z w : State N) : Prop := ∃ θ ∈ Ioo 0 (Real.pi / 2),
  z.2 ∈ ahead E z.1 θ ∧ w.1 ∈ adjacent z.1 ∧ w.2 = swirlAt E z.1 θ (cover E z.2)

theorem act_step_mono_on (hβ : 0 ≤ β) (hH : Measurable H) (hK : Measurable K)
    (h : ∀ w, Next E z w → H w ≤ K w) : act (step hβ E) H z ≤ act (step hβ E) K z := by
  have hm {F : State N → ℝ≥0∞} (hF : Measurable F) : Measurable fun w : State N =>
      ∑ y ∈ adjacent w.1, toss β E w.1 y w.2 * F (y, w.2) :=
    measurable_state fun x => Finset.measurable_fun_sum (adjacent x) fun y _ =>
      (measurable_toss hβ E x y).mul (measurable_section hF y)
  rw [act_step hβ E hH, act_step hβ E hK, act, act, lintegral_hold hβ E z (hm hH),
    lintegral_hold hβ E z (hm hK)]
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
  by_cases ha : z.2 ∈ ahead E z.1 θ
  · gcongr with y hy
    exact h _ ⟨θ, hθ, ha, hy, rfl⟩
  · rw [density, indicator_of_notMem ha, zero_mul]
    exact zero_le

theorem measurable_pushed (hβ : 0 ≤ β) (E : Axes N) (hF : Measurable H) :
    Measurable (act (step hβ E) H) := measurable_act _ hF

/-- The paths which are stopped outside a set do not leave an invariant set. -/
theorem act_restrict_mono_on (hβ : 0 ≤ β) (hA : MeasurableSet A)
    (hS : ∀ z ∈ S, ∀ w ∈ A, Next E z w → w ∈ S) : ∀ z ∈ S, ∀ H K : State N → ℝ≥0∞,
      Measurable H → Measurable K → (∀ w ∈ S, H w ≤ K w) →
        act ((step hβ E).restrict hA) H z ≤ act ((step hβ E).restrict hA) K z := by
  intro z hz H K hH hK h
  rw [act_restrict, act_restrict]
  refine act_step_mono_on hβ (hH.indicator hA) (hK.indicator hA) fun w hw => ?_
  by_cases ha : w ∈ A
  · rw [indicator_of_mem ha, indicator_of_mem ha]
    exact h w (hS z hz w ha hw)
  · rw [indicator_of_notMem ha, indicator_of_notMem ha]

/-- The states in inner environments. -/
def within (β : ℝ) (E : Axes N) : Set (State N) := {z | z.2 ∈ inner β E}

theorem next_within (hβ : 0 < β) (hz : z ∈ within β E) (h : Next E z w) : w ∈ within β E := by
  obtain ⟨θ, hθ, ha, _, he⟩ := h
  rw [cover_of_mem (covered_of_inner hz)] at he
  change w.2 ∈ inner β E
  rw [he]
  exact inner_forward hβ hz hθ ha

theorem green_mono_within (hβ : 0 < β) (hA : MeasurableSet A) (hH : Measurable H)
    (hK : Measurable K) (h : ∀ w ∈ within β E, H w ≤ K w) (hz : z ∈ within β E) :
    act (green ((step hβ.le E).restrict hA)) H z ≤ act (green ((step hβ.le E).restrict hA)) K z :=
  green_mono_on hH hK (act_restrict_mono_on hβ.le hA fun _ h1 _ _ h2 => next_within hβ h1 h2) h hz

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
