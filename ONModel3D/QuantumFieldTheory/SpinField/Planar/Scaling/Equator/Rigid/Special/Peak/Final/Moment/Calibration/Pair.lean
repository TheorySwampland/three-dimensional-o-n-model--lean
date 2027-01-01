module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Sensor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use the unweighted magnetic point in the local pair. The value of the source at that point will be estimated separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}
open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (cut dyadicCost dyadicCost_ge)
open Source.Insertion (drift coefficient)
open Source.Distant (proximity proximity_price capacity capacity_pos bulk bulk_pos ball_price exterior_sum)
open scoped Classical
variable {ρ β η γ E P Z : ℝ} {x y : Point 2} {i : Fin 3} {J : Site → ℝ}
    {Y : Site → ℝ} {s : Finset Site}
open Moment.Trial (Budget Length SourceData schedule stage hole source_zero coupled regular)
open Source.Expansion (affine)
variable {j : Site}

def joint (S : Shell ν B G) :=
  S.D*S.P.magnetic*S.μ^(-(31/8:ℝ))

theorem joint_pos (S : Shell ν B G) : 0 < joint S := by
  have := S.fraction.1
  have := S.P.magnetic_pos
  have := S.separate.pos
  unfold joint
  positivity

theorem joint_bound (S : Shell F.ν B G) (hu' : 0 < inner F z) (hx : E ≤ X^18) :
    let U := S.P.magnetic * (Trial.hole F S z)^(-(3/4:ℝ))
    let V := E * (Trial.hole F S z)^(-(25/8:ℝ))
    S.D * U * V ≤ joint S * X^18*(inner F z)^(-(31/8:ℝ)) ∧
    S.D * V * U ≤ joint S * X^18*(inner F z)^(-(31/8:ℝ)) := by
  dsimp only
  have hd' := S.separate.pos
  have hμ := S.fraction.1
  have hP := S.P.magnetic_pos
  have hi : 0 < Trial.hole F S z := mul_pos hμ hu'
  have hw : (Trial.hole F S z)^(-(3/4:ℝ))*(Trial.hole F S z)^(-(25/8:ℝ)) =
      S.μ^(-(31/8:ℝ))*(inner F z)^(-(31/8:ℝ)) := by
    rw [← rpow_add hi,show -(3/4:ℝ) + -(25/8:ℝ) = -(31/8:ℝ) by norm_num]
    exact mul_rpow hμ.le hu'.le
  have bound := mul_le_mul_of_nonneg_left hx (by positivity :
    0 ≤ S.D*S.P.magnetic*(S.μ^(-(31/8:ℝ))*(inner F z)^(-(31/8:ℝ))))
  rw [← hw] at bound
  constructor
  · refine (le_of_eq ?_).trans (bound.trans_eq ?_)
    · ring
    rw [hw,joint]
    ring
  refine (le_of_eq ?_).trans (bound.trans_eq ?_)
  · ring
  rw [hw,joint]
  ring

private theorem mixed (Y : Source.Expansion.Schedule F.ν B)
    (ht : Source.Expansion.Line F Y a l q X b u v z f 0 ω)
    (hq : q ≤ 1/8) (hp : PositiveSource f B) :
    |cov F f (F.point 0) (leg F a v z f ω)| ≤
      Y.N*(Y.P.magnetic*b^(-(3/4:ℝ)))*(Y.full*b^(-(25/8:ℝ))) ∧
    |cov F f (leg F a u 0 f ω) (F.point (F.position z))| ≤
      Y.N*(Y.full*b^(-(25/8:ℝ)))*(Y.P.magnetic*b^(-(3/4:ℝ))) := by
  have he := ht.pairing 0 (by norm_num)
  have hl := ht.regular 0 (by norm_num)
  rw [affine,zero_smul,add_zero] at he hl
  have h₀ := Endpoint.magnetic ht hp 0
  rw [Frame.position_zero] at h₀
  have hm := Endpoint.magnetic ht hp z
  exact ⟨he.cov h₀ (Endpoint.leg ht (j := z) (by simp) hq hp (hl z (by simp)) ht.right),
    he.cov (Endpoint.leg ht (j := 0) (by simp) hq hp (hl 0 (by simp)) ht.left) hm⟩

set_option maxHeartbeats 850000 in
theorem pair_bound (h : Packet F S w M a q p D l)
    (hb : 0 ≤ B) (hh : 0 ≤ H) (hσ : S.σ ≤ 1/8) (hf : SourceData f 0 B H)
    (hr : Budget S D H X) (hs : Length F w ω M p X)
    (hz : w.a ≤ ‖F.position z‖) (hv : ‖F.position z‖ ≤ 4*w.L)
    (hu : ‖F.position z‖ ≤ X) :
    |cov F f (F.point 0) (leg F a w.v z f ω)| ≤
      joint S * X^18*(inner F z)^(-(31/8:ℝ)) ∧
    |cov F f (leg F a w.u 0 f ω) (F.point (F.position z))| ≤
      joint S * X^18*(inner F z)^(-(31/8:ℝ)) := by
  let Y := schedule S hb hh (D*X^12) (F.mass f)
  have ht := Endpoint.actual_line h hb hh hf hs hz hv hu
  have hq : q ≤ 1/8 := by linarith only [hσ,show q ≤ S.σ/2 from ht.slow]
  obtain ⟨ha,hy⟩ := mixed Y ht hq (source_zero hf)
  have hx : Y.full ≤ X^18 := (Endpoint.full (S := Y)).trans (Endpoint.power hr h.budget hb hh (F.mass f)).bound
  have hu' : 0 < inner F z := by
    have := (exp_pos _).trans_le (h.range.trans ((h.aperture.trans h.inner).trans h.outer))
    exact lt_min zero_lt_one (lt_of_lt_of_le
      (pos_of_mul_pos_right this S.fraction.1.le) hz)
  have hJ := joint_bound S hu' hx
  exact ⟨ha.trans hJ.1,hy.trans hJ.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
