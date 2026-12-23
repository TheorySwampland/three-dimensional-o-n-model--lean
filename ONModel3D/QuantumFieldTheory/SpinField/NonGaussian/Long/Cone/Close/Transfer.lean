module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Laplace
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Input
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Cutoff

/-! The bounded operators of the extended kernel are the potential steps of the real one, so the positivity of all bridge times passes to the family of killed kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory Set Metric
open Kernel (Space Green Test Moments pot)
open State (Window)
open scoped ENNReal

variable {U f g v w H : Space → ℝ} {K : Space → ℝ≥0∞} {r t : ℝ} {x : Space}

theorem Window.test (h : Window f r) : Test f :=
  ⟨h.continuous,HasCompactSupport.intro (isCompact_closedBall (0:Space) r) fun x hx =>
    h.outside x (not_le.mp fun hn => hx (mem_closedBall_zero_iff.mpr hn)),h.nonneg⟩

theorem Test.window (h : Test f) : ∃ r : ℝ, ∀ s, r ≤ s → Window f s := by
  obtain ⟨r,hr⟩ := h.outside
  exact ⟨r,fun s hs => ⟨h.continuous,h.nonneg,fun x hx => hr x fun hn =>
    (hs.trans_lt hx).not_gt (mem_ball_zero_iff.mp hn)⟩⟩

theorem Dress.step_eq (h : Dress U K) (w H : Space → ℝ) (x : Space) :
    State.step U w H x = pot K (fun y => w y * H y) x := by
  refine integral_congr_ae ?_
  filter_upwards [off_point x] with y hy
  rw [h.value hy,mul_assoc]

theorem Dress.steps_eq (h : Dress U K) (w H : Space → ℝ) (j : ℕ) :
    (State.step U w)^[j] H = Kernel.steps K w H j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [Function.iterate_succ_apply',ih,h.step_eq]
    rfl

theorem Dress.chain_eq (h : Dress U K) (w b : Space → ℝ) (j : ℕ) :
    (State.step U w)^[j] (State.step U b 1) = Kernel.chain K w b j := by
  induction j with
  | zero =>
    funext x
    refine (h.step_eq b 1 x).trans ?_
    simp only [Pi.one_apply,mul_one]
    rfl
  | succ j ih =>
    funext x
    rw [Function.iterate_succ_apply',ih,h.step_eq]
    rfl

theorem moments_of {ρ : Measure ℝ} {m : ℕ → ℝ} (hρ : IsFiniteMeasure ρ) (h₀ : ρ (Iio 0) = 0)
    (h : ∀ j : ℕ, Integrable (fun t => t^j) ρ ∧ ∫ t, t^j ∂ρ = j.factorial * m j) : Moments ρ m :=
  ⟨hρ,ae_iff.mpr ((congrArg ρ (by ext t; simp)).trans h₀),fun j => (h j).1,fun j => (h j).2⟩

theorem Dress.bridged (h : Dress U K) (hb : State.Bridged U) (v : Space → ℝ) (hv : Test v) :
    Kernel.Bridged K v := by
  intro a b ha hb'
  obtain ⟨r₁,h₁⟩ := Test.window hv
  obtain ⟨r₂,h₂⟩ := Test.window ha
  obtain ⟨r₃,h₃⟩ := Test.window hb'
  obtain ⟨ρ,hρ,h₀,hm⟩ := hb v a b (max r₁ (max r₂ r₃)) (h₁ _ (le_max_left _ _))
    (h₂ _ ((le_max_left _ _).trans (le_max_right _ _)))
    (h₃ _ ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨ρ,moments_of hρ h₀ fun j => ?_⟩
  rw [← h.chain_eq]
  exact hm j

/-- The real ball mass. -/
theorem Dress.ball (h : Dress U K) (t : ℝ) : State.ball U t = Walk.size K t := by
  have hm : ∀ᵐ x : Space, U x = (K x).toReal := by
    filter_upwards [off_point 0] with y hy
    exact h.value fun hz => hy (by rw [hz,sub_zero])
  have hf := h.green.mass_finite t
  rw [State.ball,integral_congr_ae (ae_restrict_of_ae hm),integral_toReal
    h.green.continuous.measurable.aemeasurable
    (ae_lt_top h.green.continuous.measurable hf)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
