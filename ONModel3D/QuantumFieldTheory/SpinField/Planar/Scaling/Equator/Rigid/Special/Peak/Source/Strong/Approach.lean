module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the vacuum on the innermost disk, the common compact reading on the intervening annulus, and zero outside. One bound now applies at every point of the punctured plane. -/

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
open Expansion (affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}

def Approx (P : LengthPair) (d η : ℝ) (N : ℕ) :=
  ∃ M ≥ (1:ℝ), ∀ᶠ R : ℝ in atTop, ∃ W : Point 2 → ℝ,
    (∀ y, R < radius y → W y = 0) ∧
    ∀ T > (0:ℝ), R^N ≤ T^(1/d) → ∀ y ≠ 0,
      |scaled P d T y - W y| ≤ M*(R^(N+1))⁻¹*contactWeight (η/2) (radius y)

theorem approach (hη : η ∈ Ioc 0 1) (hN : 1 ≤ N)
    (ht : Tail P d) (hu : Central P d U η B)
    (hb : ∀ q : ℕ, Balance P d η N q) :
    Approx P d η N := by
  obtain ⟨j,hj⟩ := collision_choice hη.1 N
  obtain ⟨M,hM,hm⟩ := hb j
  let K := max 1 (max M B)
  have hk : 1 ≤ K := le_max_left ..
  refine ⟨K,hk,?_⟩
  filter_upwards [hj,hm,ht (N+1),eventually_ge_atTop (1:ℝ)] with R hj' hh he hR
  obtain ⟨W,hw⟩ := hh
  let Z (y : Point 2) := if R < radius y then 0 else
    if (R^j)⁻¹ ≤ ‖y‖ then W y else vacuum U y
  refine ⟨Z,fun y hy => ite_eq_left hy,?_⟩
  intro T hT hL y hy
  have hp := radius_pos hy
  have hl : R ≤ T^(1/d) := le_trans (by simpa using pow_le_pow_right₀ hR hN) hL
  unfold Z
  split
  next hy' =>
    rw [sub_zero,contactWeight,ite_eq_right (not_le.mpr (hR.trans_lt hy'))]
    exact (he T hT hl _ hy'.le).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hk) (by positivity))
  next hy' =>
    have hr := le_of_not_gt hy'
    split
    next h =>
      refine (hw T hT hL _ h hr).trans ?_
      rw [mul_assoc,mul_assoc K]
      exact mul_le_mul (le_trans (le_max_left ..) (le_max_right ..))
        (scale_weight hη hR ⟨hp,hr⟩ N) (mul_nonneg (by positivity)
          (zero_le_one.trans (shape_ge ..))) (zero_le_one.trans hk)
    next h =>
      have hi : radius y ≤ 2*‖y‖ := Collision.Ring.radius_le_two_norm _
      obtain ⟨hr',hs⟩ := hj' _ hp (by linarith only [hi,le_of_not_ge h])
      refine (hu T hT (hR.trans hl) _ hy (hr.trans hl)).trans ?_
      rw [mul_assoc K]
      exact mul_le_mul (le_trans (le_max_right ..) (le_max_right ..))
        (small_weight hη.2 hp hr' hs) (zero_le_one.trans (shape_ge ..)) (zero_le_one.trans hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
