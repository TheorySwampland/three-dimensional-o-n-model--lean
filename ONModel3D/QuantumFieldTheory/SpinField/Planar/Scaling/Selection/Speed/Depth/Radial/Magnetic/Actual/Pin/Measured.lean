module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Change
import Mathlib.Tactic.Positivity

/-! The same solution for every forcing is now pinned by its actual
finite detector value. Its limiting pin has the stationary detector
as a left inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Finset Real Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Recursion (Moving delay_summable)
open scoped Topology
open scoped Ring

variable {X E σ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter σ} {K : σ → ℕ} {γ c C δ L : ℝ}
    {V : σ → ℤ → ℕ → E →L[ℝ] E} {U : ℕ → E →L[ℝ] E}
    {J : σ → ℕ → ℕ → E →L[ℝ] X} {H : ℕ → ℕ → E →L[ℝ] X}
    (d : Window l K V X)

include d in
theorem Window.measured [l.NeBot] [CompleteSpace E] [CompleteSpace X] [FiniteDimensional ℝ X]
    (hc : 0 < c) (hV : Moving l K V U c C)
    (hδ : 0 < δ) (hJ : Sensor.Kernel l K J H δ L) (hs : Sensor.Separates U H) :
    ∃ w : Window l K V X, w.t = d.t ∧ w.ρ = min d.ρ δ ∧
      (∀ x, Sensor.law H (w.pin x) = x) ∧
      ∀ᶠ s in l, ∀ f : Source X E (K s),
        Sensor.response (K s) (J s) (fun j => w.solve s j f) = f.1 := by
  obtain ⟨e,he,ht,hr⟩ := d.calibration hc hV hδ hJ hs
  let F (s) := (d.detector J s)⁻¹ʳ
  let R (s) := change (F s) (d.measure J s)
  refine ⟨⟨d.pin.comp e.symm.toContinuousLinearMap,d.injective.comp e.symm.injective,
    fun s j => (d.solve s j).comp (R s),?_,min d.ρ δ,lt_min d.positive hδ,d.t,d.rate,?_⟩,
    rfl,rfl,fun x => ?_,?_⟩
  · intro x j
    simp only [ContinuousLinearMap.comp_apply,R,change_pure]
    exact d.solve_limit (((ContinuousLinearMap.apply ℝ X x).continuous.tendsto _).comp ht) j
  · rintro γ ⟨hγ,hγ'⟩
    have hu : γ ∈ Set.Ioo (0:ℝ) d.ρ := ⟨hγ,hγ'.trans_le (min_le_left _ _)⟩
    obtain ⟨B,hB,hb⟩ := d.bound γ hu
    obtain ⟨P,hP,hp⟩ := d.measure_bound hJ hu (hγ'.trans_le (min_le_right _ _))
    let M := ‖e.symm.toContinuousLinearMap‖ + 1
    have hm : 0 < M := by unfold M; positivity
    have hF : ∀ᶠ s in l, ‖F s‖ ≤ M := ht.norm.eventually_le_const (lt_add_one _)
    refine ⟨B * (M * (1+P)+1),by positivity,?_⟩
    filter_upwards [hb,hp,hF] with s h₁ h₂ h₃ f
    have hl := mul_le_mul_of_nonneg_left (change_bound h₃ hP h₂ f) hB.le
    rw [← mul_assoc] at hl
    obtain ⟨ha,hb'⟩ := h₁ (R s f)
    refine ⟨fun j => (ha j).trans (mul_le_mul_of_nonneg_right hl (discount_pos _ _).le),
      fun j hj => ?_⟩
    have heq : input X E (K s) j (R s f) = input X E (K s) j f := by
      rw [input_mem _ hj,input_mem _ hj]
      rfl
    have hg := hb' j hj
    rw [heq] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
      (discount_pos _ _).le) (pow_nonneg d.rate.1 _))
  · exact (he (e.symm x)).symm.trans (e.apply_symm_apply x)
  · filter_upwards [hr] with s h₁ f
    have h₂ : ∀ x, d.measure J s (F s x,0) = x := h₁
    have h₃ := change_read h₂ f
    rw [measure_apply] at h₃
    exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
