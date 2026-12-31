module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Near.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separate the local data at one endpoint from arbitrary exterior
fields. These same bounds also apply after any sufficiently wide cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Motion (LengthPair Carries)
open scoped Topology
open scoped Classical

open Equator.Quiet.Profile.Insertion (PositiveSource cut_mem cut_one)
open Cloud (Regular)

structure Test (f ω : Point 2 → ℝ) (H : ℝ) (x : Point 2) : Prop where
  whole : Optics.Whole f
  bounded : ∀ y, f y ∈ Icc 0 ceiling
  smooth : ContDiff ℝ 1 f
  continuous : Continuous ω
  size : 200 ≤ H
  length : |ω x| ≤ H
  varies : ∀ z, dist z x ≤ 1 → ∀ y, dist y z ≤ 1 → |f y - f z| ≤ H * dist y z

variable {f ω : Point 2 → ℝ} {H L σ b d : ℝ} {x p : Point 2}

theorem tests (hd : d ∈ Icc 2 3) : ∃ H ≥ (200:ℝ), ∀ L ≥ (1:ℝ),
    ∀ p : Point 2, radius p ≤ 2 → ∀ x : Point 2, radius x ≤ 2*L →
      Test (density d L p) (logSize L p) H x := by
  obtain ⟨C,_,hc⟩ := window_lipschitz d
  refine ⟨max 200 C,le_max_left ..,?_⟩
  intro L hl p hp x hx
  have hx' := (Collision.norm_le_radius x).trans hx
  refine ⟨whole_size (zero_lt_one.trans_le hl) hd.1 p,range hd L hp,smooth d L p,
    (log_smooth L p).continuous,le_max_left ..,
    (log_local hl hp (by linarith only [hx',hl])).trans (le_max_left ..),?_⟩
  intro z hz y hy
  have h₁ := norm_le_norm_sub_add z x
  have h₂ := norm_le_norm_sub_add y z
  rw [← dist_eq_norm] at h₁ h₂
  exact (hc L hl p hp y z (by linarith only [h₂,h₁,hl,hx',hz,hy]) (by linarith only [h₁,hz,hx',hl])).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

theorem power_le (hσ : σ ≤ 1) {r : ℝ} (hr : r ∈ Icc 0 1) :
    r ≤ r^σ := by
  rcases hr.1.eq_or_lt with he|he
  · rw [← he]
    exact rpow_nonneg le_rfl _
  exact (rpow_one r).symm.trans_le (rpow_le_rpow_of_exponent_ge he hr.2 hσ)

namespace Test

variable (a : Test f ω H x)
include a

theorem positive (i : ℕ) : PositiveSource (Optics.window f i) ceiling := by
  obtain ⟨_,hc⟩ := a.whole.applied (fun y => (a.bounded y).1)
  exact ⟨(hc i).compact.choose_spec.1.compact,fun y =>
    ⟨(hc i).2 y,(mul_le_of_le_one_right (a.bounded y).1 (cut_mem _ _).2).trans (a.bounded y).2⟩⟩

theorem holder (hσ : σ ≤ 1) {z y : Point 2} (hz : dist z x ≤ 1) (hy : dist y z ≤ 1) :
    |f y-f z| ≤ H * dist y z ^ σ :=
  (a.varies z hz y hy).trans (mul_le_mul_of_nonneg_left
    (power_le hσ ⟨dist_nonneg,hy⟩) (by linarith only [a.size]))

theorem regular (hσ : σ ≤ 1) (hb : 34*b ≤ 1) {i : ℕ} (hi : ‖x‖+2 ≤ i)
    {z : Point 2} (hz : dist z x ≤ 1) : Cloud.Regular (Optics.window f i) z σ H b := by
  intro y hy
  have h₁ := norm_le_norm_sub_add z x
  have h₂ := norm_le_norm_sub_add y z
  rw [← dist_eq_norm] at h₁ h₂
  rw [Optics.window,Optics.window,cut_one (by positivity) (by linarith only [h₁,h₂,hz,hy,hb,hi]),
    cut_one (by positivity) (by linarith only [h₁,hz,hi]),mul_one,mul_one]
  exact a.holder hσ hz (hy.trans hb)

end Test

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
