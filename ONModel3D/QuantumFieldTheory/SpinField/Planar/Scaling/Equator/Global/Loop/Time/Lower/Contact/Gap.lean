module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Fixed positive physical gaps persist in all sufficiently large sampled disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

variable {R : Set ℂ}

theorem size (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (hw : Sweep.Window R) :
    ∃ K : ℝ, ∀ i, ∀ a ∈ test t ω R i 0, ‖position (ω i) a‖ ≤ exp (t i)*K := by
  obtain ⟨K,hK⟩ := hw.bounded.exists_norm_le
  refine ⟨K,fun i a ha => ?_⟩
  obtain ⟨z,hz,he⟩ := (mem_sites (hw.magnify (exp_pos (t i))).bounded).mp ha
  rw [← he, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hK z hz) (exp_pos _).le

theorem distance (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ)
    (hx : Tendsto x U (𝓝 s)) (hw : Sweep.Window R)
    {a b : ℝ} (hi : closure R ⊆ openWing (exp s) a b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in U, ∀ᶠ n in atTop,
      center t x ω i n ⊆ Plane.layer n ∧
      ∀ p ∈ test t ω R i 0, ∀ q ∈ center t x ω i n,
        exp (t i)*d ≤ ‖position (ω i) p - position (ω i) q‖ := by
  obtain ⟨r,hr,hR⟩ := ((show ∀ᶠ r in 𝓝[>] (exp s), exp s < r
      from self_mem_nhdsWithin).and
    ((eventually_subset_openWing hw hi).filter_mono nhdsWithin_le_nhds)).exists
  let d := (r - exp s)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hr)
  refine ⟨d,hd,?_⟩
  filter_upwards [hx.rexp.eventually_lt_const (lt_add_of_pos_right _ hd)] with i hi'
  filter_upwards [Plane.Limit.eventually_layer (center t x ω i 0)] with n hn
  refine ⟨hn,?_⟩
  intro p hp q hq
  obtain ⟨z,hz,he⟩ := (mem_sites (hw.magnify (exp_pos (t i))).bounded).mp hp
  have h₀ : r < ‖z‖ := by
    simpa only [mem_closedBall,dist_zero_right,not_le] using (hR hz).2
  have h₁ : ‖position (ω i) q‖ < exp (t i)*exp (x i) := by
    simpa only [mem_ball,dist_zero_right] using
      (mem_sites (isBounded_ball (x := (0:ℂ)) (r := exp (t i)*exp (x i)))).mp hq
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [← he, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  have h₂ : d + exp (x i) ≤ ‖z‖ := by unfold d at *; linarith only [hi',h₀]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (exp_pos (t i)).le]

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
