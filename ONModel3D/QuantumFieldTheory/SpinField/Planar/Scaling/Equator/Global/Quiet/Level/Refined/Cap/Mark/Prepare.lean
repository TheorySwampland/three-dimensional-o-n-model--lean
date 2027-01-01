module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adding the vacuum to an exponentially prepared family preserves the preparability estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark


open Critical Critical.Interaction Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (Test Placement)
open scoped Topology InnerProductSpace Matrix

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s R θ : ℝ}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {d : Scalar.Law Q c Δ} {a b : Test Q c} {w : ℂ}

open Metric
open Fast (vector)
open Scalar (generators generated Acts)
open Cap.Cross (Leg)
open Disk (pole circle_pos)

variable {B D : VonNeumannAlgebra H} {Ω x z : H} {V : Motion H} {K : Submodule ℂ H} {C : ℝ}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
local notation "L" => generated (generators j c)

open Read.Mix (direction norm_direction)
variable {α : ℂ} {q : ℝ}

theorem ready (hΩ : ‖Ω‖ = 1) (hα : ‖α‖ ≤ 1/2) (h : Fast.Ready B Ω x A) :
    Fast.Ready B Ω (trial Ω α x) (10*A+1) := by
  let X := Ω + α • x
  let c := (‖X‖:ℂ)⁻¹
  have hn : 1/2 ≤ ‖X‖ := lower hΩ h.unit hα
  have hp : 0 < ‖X‖ := by linarith only [hn]
  have hc : ‖c‖ ≤ 2 := by
    rw [show c = (‖X‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hn).trans (by norm_num)
  have hu := norm_direction (norm_pos_iff.mp hp)
  have ha := h.one
  refine ⟨by linarith,hu,fun k hk => ?_⟩
  obtain ⟨Y,hY⟩ := h.fit (k+1) (by linarith only [hk])
  let T := (1 : H →L[ℂ] H) + α • Y
  have ht : T ∈ B.commutant := add_mem (one_mem _)
    (B.commutant.toStarSubalgebra.smul_mem hY.remote _)
  refine Fast.normalize (by linarith only [ha] : 0 < 10*A) hk hu
    (B.commutant.toStarSubalgebra.smul_mem ht c) ?_ ?_
  · have hn : ‖T‖ ≤ 2 * exp (3*A*(k+1)) := by
      refine (norm_add_le ..).trans ?_
      rw [norm_smul,two_mul]
      have he : 1 ≤ exp (3*A*(k+1)) := one_le_exp_iff.mpr
        (mul_nonneg (by linarith only [ha]) (by linarith only [hk]))
      exact add_le_add ((show ‖(1 : H →L[ℂ] H)‖ ≤ 1 from ContinuousLinearMap.norm_id_le).trans he)
        ((mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hα])).trans hY.norm)
    rw [norm_smul]
    refine (mul_le_mul hc hn (norm_nonneg _) (by norm_num)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ)*2 ≤ 3+1).trans (add_one_le_exp 3))
      (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    nlinarith only [ha,mul_le_mul_of_nonneg_left hk (zero_le_one.trans ha)]
  change ‖c • X - c • (Ω + α • Y Ω)‖ ≤ _
  rw [← smul_sub,show X - (Ω + α • Y Ω) = α • (x - Y Ω) by
    rw [smul_sub]; exact add_sub_add_left_eq_sub _ _ _,norm_smul,norm_smul]
  refine (mul_le_mul hc (mul_le_mul hα hY.error (norm_nonneg _) (by norm_num))
    (by positivity) (by norm_num)).trans ?_
  rw [show 2*((1:ℝ)/2*(2*exp (-(k+1)))) = 2*exp (-(k+1)) by ring]
  refine (mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 1+1).trans (add_one_le_exp 1))
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
