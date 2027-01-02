module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Mix
import Mathlib.Tactic.Linarith

/-! Close the induction with the common limit of all sufficiently narrow
smooth products. No exchange of two unbounded limiting integrands is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open MeasureTheory Filter Finset
open Meet.Marker (word)
open scoped Classical Topology

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [DecidableEq I] {Q F : I → ℕ → Ω → ℝ} {i : I}
    {S : Finset I} {t : I → ℕ} {n N : ℕ} {ε Y : ℝ}

def UniformLimit (μ : Measure Ω) (F : I → ℕ → Ω → ℝ) (Y : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ t : I → ℕ, (∀ i, N ≤ t i) →
    |(∫ ω, ∏ i, F i (t i) ω ∂μ) - Y| ≤ ε

theorem Step.bound (h : Step μ Q F)
    (hv : ∀ t : I → ℕ, (∀ i, N ≤ t i) → |(∫ ω, ∏ i, F i (t i) ω ∂μ) - Y| ≤ ε)
    (S : Finset I) (t : I → ℕ) (ht : ∀ i, N ≤ t i) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, |mixed μ Q F S t n - Y| ≤ ε+r := by
  induction S using Finset.induction_on generalizing t r with
  | empty =>
    exact .of_forall fun n => by
      rw [mixed_empty]
      exact (hv t ht).trans (le_add_of_nonneg_right hr.le)
  | @insert i S hi ih =>
    obtain ⟨m,hm,hstep⟩ := h.change hi t N (half_pos hr)
    have ht' (j) : N ≤ Function.update t i m j := by
      by_cases hj : j = i
      · simpa [hj] using hm
      simpa [hj] using ht j
    filter_upwards [hstep,ih _ ht' (half_pos hr)] with n h₁ h₂
    refine (abs_sub_le _ (mixed μ Q F S (Function.update t i m) n) _).trans ?_
    linarith only [h₁,h₂]

theorem Step.converges (h : Step μ Q F) (hv : UniformLimit μ F Y) :
    Tendsto (fun n => ∫ ω, ∏ i, Q i n ω ∂μ) atTop (𝓝 Y) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ha := div_pos he (by norm_num : (0:ℝ) < 3)
  obtain ⟨N,hN⟩ := hv _ ha
  filter_upwards [h.bound hN univ (fun _ => N) (fun _ => le_rfl) ha] with n hn
  rw [mixed_all] at hn
  rw [Real.dist_eq]
  exact hn.trans_lt (by linarith only [he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
