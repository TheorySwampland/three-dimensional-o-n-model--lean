module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At an arbitrary fixed positive intensity the optical density
and both translates are controlled by one family of tests.
This proves the bounded-chart input of spherical regularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point radius)
open Optics (window)
open Expansion (affine response curve Schedule)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Primitive (Control)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d U : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f L : Point 2 → ℝ} {g : Control}

open Strong (density)
open Strong.Regular (Local value)

theorem local_law (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2) (hd : d ∈ Icc 2 3) (g : Control)
    (hc : ∀ B > (0:ℝ), ∃ S : Frame.Shell ν B g, ∃ J > (0:ℝ), Near.Bound S 1 J U A φ) :
    Local A φ d U := by
  intro T hT
  obtain ⟨B,hB,H,hH,hf⟩ := chart hT hd
  obtain ⟨S,J,hJ,hc'⟩ := hc (2*B) (by positivity)
  obtain ⟨K,hK,hr⟩ := derivative h A hρ S hc' hJ hB hH
  refine ⟨max K (7*K*(2/T)),_,half_pos (half_pos S.holder.1),?_⟩
  intro p y hp hy hy'
  have hy₂ := (Collision.norm_le_radius _).trans hy
  have hn := (rpow_pos_of_pos (norm_pos_iff.mpr hy') (-5+(S.σ/2)/2)).le
  have h₀ (t) (ht : t ∈ Icc (T/2) (2*T)) :
      Input B H (t • density d 1 p) (logarithm d t p) y := by
    simpa only [add_zero] using hf t ht 0 (by norm_num) p y hp hy
  refine ⟨(hr (h₀ T (by constructor <;> linarith only [hT])) hy' hy₂).1.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) hn),fun t ht => ?_⟩
  have he := h₀ t ht
  have hu : Input B H (t • density d 1 p) (logarithm d t p + 1) y :=
    hf t ht 1 abs_one.le p y hp hy
  have hv : Input B H (t • density d 1 p) (logarithm d t p - 1) y := by
    rw [sub_eq_add_neg]
    exact hf t ht (-1) (by norm_num) p y hp hy
  have hs : Optics.Whole (t • density d 1 p) := by
    simpa only [affine,zero_smul,add_zero] using he.full hB (t := 0) (by simp)
  refine (rate_bound h A hρ ht hT hd hy' rfl rfl hs (hr hu hy' hy₂).1
    (hr hv hy' hy₂).1 (hr he hy' hy₂).2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hn)
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
