module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Definition
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.L2Space

/-! The potential of a window for a locally integrable kernel. It is continuous and bounded on every ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Metric
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Convolution

/-- A nonnegative even locally integrable kernel which is bounded away from the origin, has a positive
lower bound on every ball and no finite bound at the origin. -/
structure Regular (G : Space → ℝ) : Prop where
  measurable : Measurable G
  nonneg : ∀ x, 0 ≤ G x
  even : ∀ x, G (-x) = G x
  integrable : ∀ R : ℝ, IntegrableOn G (closedBall 0 R)
  away : ∀ r R : ℝ, 0 < r → ∃ B : ℝ, 0 < B ∧ ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → G x ≤ B
  lower : ∀ R : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ x, x ≠ 0 → ‖x‖ ≤ R → c ≤ G x
  blow : ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≠ 0 → ‖x‖ ≤ δ → K ≤ G x

/-- The potential of the function f. -/
def pot (G f : Space → ℝ) (x : Space) : ℝ := ∫ y, G (x-y) * f y

variable {G f h : Space → ℝ} {ρ R : ℝ}

theorem Window.compact (h : Window f ρ) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0:Space) ρ) fun x hx => h.outside x (by
    simpa only [mem_closedBall,dist_zero_right,not_le] using hx)

theorem Window.integrable (h : Window f ρ) : Integrable f :=
  h.continuous.integrable_of_hasCompactSupport (Window.compact h)

theorem Window.bounded (h : Window f ρ) : ∃ C : ℝ, 0 < C ∧ ∀ x, f x ≤ C := by
  obtain ⟨C,hC⟩ := h.continuous.bounded_above_of_compact_support (Window.compact h)
  exact ⟨max C 1,lt_max_of_lt_right one_pos,fun x =>
    ((le_abs_self _).trans (hC x)).trans (le_max_left _ _)⟩

theorem Window.mul (h : Window f ρ) {u : Space → ℝ} (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) :
    Window (fun x => f x * u x) ρ :=
  ⟨h.continuous.mul hu,fun x => mul_nonneg (h.nonneg x) (hn x),fun x hx => by
    rw [h.outside x hx,zero_mul]⟩

theorem Window.mono (h : Window f ρ) (hR : ρ ≤ R) : Window f R :=
  ⟨h.continuous,h.nonneg,fun x hx => h.outside x (hR.trans_lt hx)⟩

theorem Regular.locally (hG : Regular G) : LocallyIntegrable G := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  exact (hG.integrable R).mono_set hR

theorem pot_convolution (G f : Space → ℝ) (x : Space) :
    pot G f x = (G ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x := by
  rw [pot,convolution_def]
  exact (integral_sub_left_eq_self (fun z => G z * f (x-z)) volume x).symm.trans (by
    simp only [sub_sub_cancel]) |>.symm

theorem Regular.pot_continuous (hG : Regular G) (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (pot G f) := by
  rw [funext (pot_convolution G f)]
  exact hc.continuous_convolution_right _ hG.locally hf

theorem Regular.pot_nonneg (hG : Regular G) (hf : ∀ x, 0 ≤ f x) (x : Space) : 0 ≤ pot G f x :=
  integral_nonneg fun y => mul_nonneg (hG.nonneg _) (hf y)

theorem Regular.pot_bounded (hG : Regular G) (hf : Continuous f) (hc : HasCompactSupport f) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ R → pot G f x ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn
    (hG.pot_continuous hf hc).continuousOn
  exact ⟨max C 1,lt_max_of_lt_right one_pos,fun x hx => ((le_abs_self _).trans
    (hC x (by simpa using hx))).trans (le_max_left _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
