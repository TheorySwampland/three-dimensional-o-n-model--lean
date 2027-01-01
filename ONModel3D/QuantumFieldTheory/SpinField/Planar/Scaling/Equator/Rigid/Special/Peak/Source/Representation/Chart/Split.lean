module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Probe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same plateau splits any direction into two summands which each avoid the remote endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

open Critical Stress.Fixed
open Optics (Whole intensity result)
open Equator.Quiet.Profile.Insertion (Frame)

variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a q w l : ℕ → ℝ} {C d h T : ℝ} {φ : ℝ → ℝ}
    (h₀ : Cloud.Route u F ν a q w l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    (hx : Mixed.Scalar u (Cloud.time F) (Reference.reading F a))
    (hd : 2 ≤ d)

open Insertion (plateau plateau_far_first plateau_far_second)
variable {P : LengthPair} {K : ℝ} {f : Point 2 → ℝ}

def small (ε : ℝ) := min ε (min (ε/4) ((ε/4)^2))

theorem small_pos (hε : 0 < ε) : 0 < small ε := by unfold small; positivity

theorem split_test (hf : Vanishes z f) {g : Point 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ∀ x, g x ∈ Icc 0 1) :
    Vanishes z (f*g) ∧ fare z (f*g) ≤ fare z f ∧ (Confined f → Confined (f*g)) := by
  have he (x) : |(f*g) x| ≤ |f x| := by
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hh x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh x).2
  obtain ⟨B,hB⟩ := hf.1.2
  have hv : Vanishes z (f*g) := ⟨⟨hf.1.1.mul hg,B,fun x => (he x).trans (hB x)⟩,
    by simp [hf.2.1],by simp [hf.2.2]⟩
  refine ⟨hv,fare_mono hv hf he,?_⟩
  rintro ⟨R,hR⟩
  exact ⟨R,fun x hx => by simp [hR x hx]⟩

theorem confined_bound (hs : ∀ L x y, P L x y = P L y x) (hc : Covariant P)
    (hd : d ≠ 0) (hp : DifferentiablePair P) (hT : 0 < T) (hε : 0 < ε)
    (hK : 0 ≤ K) (h : NearCost P d T (small ε) K) (hz : ε ≤ chord 0 z)
    (hf : Vanishes z f) (ht : Confined f) :
    |Cap.slope (unitField P d) d T z f| ≤ sphereDensity 3 z * (2*K) * fare z f := by
  have hn : z ≠ 0 := fun he => hε.not_ge (hz.trans_eq (by rw [he,Cap.chord_self]))
  have hu : small ε ≤ chord 0 z := (min_le_left ..).trans hz
  have he (x) : plateau ε x ∈ Icc 0 1 := Cap.outside_mem _ _
  obtain ⟨h₁,h₁',h₁''⟩ := split_test hf (Insertion.plateau_smooth ε) he
  have hv (x) : (1 - plateau ε) x ∈ Icc 0 1 := by
    simp only [Pi.sub_apply,Pi.one_apply]
    exact ⟨sub_nonneg.mpr (he x).2,sub_le_self _ (he x).1⟩
  obtain ⟨h₂,h₂',_⟩ := split_test hf
    (show ContDiff ℝ ∞ (1 - plateau ε) from contDiff_const.sub (Insertion.plateau_smooth ε)) hv
  have hs₁ : Away 0 (small ε) (f * plateau ε) := fun x hx =>
    (min_le_of_right_le (min_le_left ..)).trans
      (plateau_far_first hε (fun e => hx (by simp [e])))
  have hs₂ : Away z (small ε) (f * (1 - plateau ε)) := fun x hx =>
    (min_le_of_right_le (min_le_right ..)).trans
      (plateau_far_second hε hz (fun e => hx (by simp [e])))
  have hl := opposite hs hc hT h hu hn h₁ hs₁ (h₁'' ht)
  have hr := h z hu _ h₂ hs₂
  have hm := mul_nonneg (sphereDensity_pos 3 z).le hK
  have hj := slope_add hp hd hT hn h₁.1 h₂.1
  rw [show f * plateau ε + f * (1-plateau ε) = f by ring] at hj
  rw [hj]
  exact (abs_add_le ..).trans ((add_le_add (hl.trans (mul_le_mul_of_nonneg_left h₁' hm))
    (hr.trans (mul_le_mul_of_nonneg_left h₂' hm))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
