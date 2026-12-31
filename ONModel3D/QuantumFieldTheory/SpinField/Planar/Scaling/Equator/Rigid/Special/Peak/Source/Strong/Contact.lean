module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Join the compensated near estimate to the ordinary separated price. This gives one real envelope for every affine segment, including its central field. -/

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
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}

def shape (η r : ℝ) := max 1 (r^(η-5))

theorem shape_ge (η r : ℝ) : 1 ≤ shape η r := le_max_left ..

def Contact (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (φ : ℝ → ℝ) (U H η B : ℝ) :=
  ∀ {f ω : Point 2 → ℝ} {y : Point 2}, Check f ω H y → y ≠ 0 →
    (∀ p, ‖p‖ ≤ 1 → |ω p| ≤ H) →
    |compactPair A φ f ω 0 y - vacuum U y| ≤ B*shape η (radius y)

theorem contact (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hM : 1 ≤ M) (e : Bills u F a l H M S.σ)
    (hJ : 0 < J) (hh : Near.Bound S 1 J U A φ) (hH : 200 ≤ H) :
    ∃ B ≥ (1:ℝ), Contact (F := F) (a := a) A φ U H S.η B := by
  let s := 1/(8*S.W)
  have hw : 1 ≤ S.W := by linarith only [S.wide.2]
  have hs : s ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold s; positivity,(div_le_one (by positivity : 0 < 8*S.W)).mpr
      (by linarith only [hw])⟩
  let R := max H (exp (2*H))
  have hR : 1 ≤ R := le_trans (by linarith only [hH] : 1 ≤ H) (le_max_left ..)
  let B := max 1 (max (J*R^2*2^(-(S.η-5))) (S.D*(M^5/s^4)^2 + U^2/s^6))
  refine ⟨B,le_max_left ..,?_⟩
  intro f ω y t hy hm
  have hy' := norm_pos_iff.mpr hy
  have hp := radius_pos hy
  by_cases hx : s ≤ ‖y‖
  · have hv : |vacuum U y| ≤ U^2/s^6 := by
      rw [vacuum,abs_of_nonneg (by positivity : 0 ≤ U^2/radius y^6)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hs.1 _)
        (pow_le_pow_left₀ hs.1.le (hx.trans (Collision.norm_le_radius y)) _)
    refine (abs_sub ..).trans ((add_le_add (rough h A S.separate hM e hs hx t) hv).trans ?_)
    exact le_trans (le_trans (le_max_right ..) (le_max_right ..))
      (le_mul_of_one_le_right (zero_le_one.trans (show 1 ≤ B from le_max_left ..)) (shape_ge ..))
  have hr : S.W*‖y‖ ≤ 1/8 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 8*S.W)).mp (le_of_not_ge hx)
    linarith only [ht]
  have hh' : 34*S.μ ≤ 1 := by
    have hm' := S.fraction.2
    unfold Frame.Shell.δ at hm'
    linarith only [hm']
  have hv := hh R hR f ω t.left.whole t.left.bounded t.left.smooth t.left.continuous
    (fun z hz p hp' => (t.left.holder (by linarith only [S.reserve,S.small.2])
      (by rwa [dist_zero_right] : dist z 0 ≤ 1) (hp'.trans hh')).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (rpow_nonneg dist_nonneg _)))
    (fun z hz => (exp_le_exp.mpr (by linarith only [hm z hz] : 2*1*|ω z| ≤ 2*H)).trans
      (le_max_right ..)) y hy hr
  have he := rpow_le_rpow_of_nonpos (by positivity : 0 < radius y/2)
    (by linarith only [show radius y ≤ 2*‖y‖ from Collision.Ring.radius_le_two_norm y] : radius y/2 ≤ ‖y‖)
    (by linarith only [S.small.2] : S.η-5 ≤ 0)
  rw [div_rpow hp.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at he
  rw [show -5+S.η = S.η-5 by ring] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ J*R^2)).trans ?_)
  rw [mul_comm (radius y ^ (S.η-5)),← mul_assoc]
  exact mul_le_mul (le_trans (le_max_left ..) (le_max_right ..)) (le_max_right ..)
    (by positivity) (zero_le_one.trans (show 1 ≤ B from le_max_left ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
