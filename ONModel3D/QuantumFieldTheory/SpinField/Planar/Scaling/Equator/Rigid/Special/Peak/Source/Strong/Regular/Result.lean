module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Regular.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The same fixed chart transports the compensated value and its derivative throughout a full neighborhood of each positive amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Motion (unitField roundLog)
open scoped Classical

namespace Regular

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a : ℕ → ℝ} {φ : ℝ → ℝ} {η d U C : ℝ}
    {A : Mixed.Table u ν (time F) (Reference.reading F a)}
    {D : ℝ → Point 2 → ℝ}

theorem fee {z x : Point 2} (hη : 0 < η) (hx : x ≠ 0)
    (hz : z ≠ 0) (hs : radius z ≤ 2) (hr : radius z ≤ radius x)
    (hl : min (radius x) 1/2 ≤ radius z) :
    (radius z/radius x)^6 * (C * ‖z‖^(-5+η)) ≤
      |C| * (2^(η - min η 1) * 2^(-(min η 1-5))) * 2^12 * contactWeight (min η 1) (radius x) := by
  let q := min η 1
  have hq : q ∈ Ioc (0:ℝ) 1 := ⟨lt_min hη one_pos,min_le_right ..⟩
  have hp := radius_pos hz
  have hp' := radius_pos hx
  have hn := norm_pos_iff.mpr hz
  have hm : ‖z‖ ≤ 2 := (Collision.norm_le_radius _).trans hs
  have he : radius z ≤ 2*‖z‖ := Collision.Ring.radius_le_two_norm z
  have h₁ : ‖z‖^(η-q) ≤ (2:ℝ)^(η-q) :=
    rpow_le_rpow hn.le hm (sub_nonneg.mpr (min_le_left ..))
  have h₂ : ‖z‖^(q-5) ≤ (2:ℝ)^(-(q-5))*shape q (radius z) := by
    refine (rpow_le_rpow_of_nonpos (half_pos hp) (by linarith only [he] : radius z/2 ≤ ‖z‖)
      (by linarith only [hq.2] : q-5 ≤ 0)).trans ?_
    rw [div_rpow hp.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
  have h₃ := Weak.move_weight hq hp' hp hs hr hl
  rw [show -5+η = (η-q)+(q-5) by ring,rpow_add hn]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self C)
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity) (abs_nonneg _))
    (by positivity : 0 ≤ (radius z/radius x)^6)) ?_
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ |C| * (2^(η-q)*2^(-(q-5))) by positivity)) (le_of_eq ?_))
  · ring
  unfold q
  ring

theorem regular (h : Local A φ d U) (hd : 0 < d)
    (hc : Dilates (Optics.result A φ d))
    (hD : ∀ T > (0:ℝ), ∀ x ≠ 0,
      HasDerivAt (fun t => constantKernel (unitField (Optics.result A φ d) d) t x) (D T x) T)
    (T : ℝ) (hT : 0 < T) :
    ∃ (B η : ℝ) (V : Set ℝ), 0 < η ∧ V ∈ 𝓝 T ∧ V ⊆ Ioi 0 ∧
      (∀ x ≠ 0, |constantKernel (unitField (Optics.result A φ d) d) T x - vacuum U x| ≤
        B * contactWeight η (radius x)) ∧
      ∀ t ∈ V, ∀ x ≠ 0, |D t x| ≤ B * contactWeight η (radius x) := by
  obtain ⟨C,η,hη,hh⟩ := h T hT
  refine ⟨|C| * (2^(η - min η 1) * 2^(-(min η 1-5))) * 2^12,min η 1,
    Icc (T/2) (2*T),lt_min hη one_pos,Icc_mem_nhds (half_lt_self hT)
      (by linarith only [hT]),fun _ ht => (half_pos hT).trans_le ht.1,?_,?_⟩
  · intro x hx
    obtain ⟨p,z,hp,hs,hz,hr,hl,hc'⟩ := Weak.pivot (U := U) A hc hd hx
    rw [hc' T hT,abs_mul,abs_of_nonneg (pow_nonneg
      (div_nonneg (radius_pos hz).le (radius_pos hx).le) 6)]
    exact (mul_le_mul_of_nonneg_left (hh p z hp hs hz).1
      (pow_nonneg (div_nonneg (radius_pos hz).le (radius_pos hx).le) 6)).trans
      (fee hη hx hz hs hr hl)
  intro t ht x hx
  have ht' := (half_pos hT).trans_le ht.1
  obtain ⟨p,z,hp,hs,hz,hr,hl,hc'⟩ := Weak.pivot (U := U) A hc hd hx
  let w := (radius z/radius x)^6
  have hw : 0 < w := pow_pos (div_pos (radius_pos hz) (radius_pos hx)) _
  have he : HasDerivAt (value A φ d p z) (D t x / w) t := by
    refine ((((hD t ht' x hx).sub_const (vacuum U x)).div_const w).add_const
      (vacuum U z)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht'] with s hu
    simp only [hc' s hu]
    change value A φ d p z s = w * (value A φ d p z s - vacuum U z) / w + vacuum U z
    rw [mul_div_cancel_left₀ _ hw.ne',sub_add_cancel]
  have h₀ := (hh p z hp hs hz).2 t ht
  rw [he.deriv,abs_div,abs_of_pos hw,div_le_iff₀ hw,mul_comm _ w] at h₀
  exact h₀.trans (fee hη hx hz hs hr hl)

end Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
