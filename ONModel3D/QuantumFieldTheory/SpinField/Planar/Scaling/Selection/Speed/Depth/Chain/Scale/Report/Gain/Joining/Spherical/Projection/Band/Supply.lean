module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Center
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose a common placement radius and norm constant before
selecting a long block length. The arc neighborhood may depend
on that fixed length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Acceleration
open Acceleration.Shift

namespace Band

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

def moved (n : ℕ) (v : W) (L : U ≃L[ℝ] U) (z : Point 2) :=
  (move z).comp (recover X n v L)

structure Panel (n : ℕ) (v : W) (L : U ≃L[ℝ] U) (c K : ℝ) : Prop where
  scale : ∀ y, X.m.i (L y) = (X.m.t^n) (X.m.i y)
  back : ∀ y, ‖L.symm y‖ ≤ (B^n)^3 * ‖y‖
  place : ∀ z y, move z (X.arc n v (X.m.S y)) = moved X n v L z (L y)
  norm : ∀ z, ‖moved X n v L z‖ ≤ K
  near : ∀ z, ‖z‖ ≤ c → ‖1 - X.m.Q.comp (moved X n v L z)‖ ≤ 1/4
  high : ∀ z x, X.m.Q x = 0 →
    ‖move z (X.arc n v x)‖ ≤ K * (B^n)^(-d) * ‖x‖

set_option maxRecDepth 4096 in
theorem supply (hp : p ≤ 3) (hd : 3 < d) :
    ∃ c > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, ∃ L : U ≃L[ℝ] U,
      ∀ᶠ v in 𝓝 X.base, Panel X n v L c K := by
  obtain ⟨c,hc,hz⟩ := continuity X
  obtain ⟨_,_,hL⟩ := propagation X.m
  have hg : 0 ≤ X.m.gain := norm_nonneg _
  let K := 1 + X.m.gain + ‖packet X.m‖
  have hK : 1 ≤ K := by unfold K; linarith only [hg,norm_nonneg (packet X.m)]
  have ht := (radius X hd).const_mul ((1+X.m.gain)*‖X.m.S‖)
  rw [mul_zero] at ht
  have ht' := ht.const_mul ‖X.m.Q‖
  rw [mul_zero] at ht'
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [ht.eventually_le_const one_pos,ht'.eventually_le_const
    (by norm_num : (0:ℝ) < 1/8)] with n he he'
  obtain ⟨L,h,_⟩ := hL n
  refine ⟨L,?_⟩
  filter_upwards [X.close n] with v hv
  have hu := restore X hp h (hv n le_rfl)
  refine ⟨h,cubic X hp h,?_,?_,?_,?_⟩

  · intro z y
    simp only [moved,recover,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,L.symm_apply_apply]
  · intro z
    refine ((move z).opNorm_comp_le (recover X n v L)).trans
      ((mul_le_of_le_one_left (norm_nonneg (recover X n v L)) (Shift.norm_le z)).trans ?_)
    have ha := hu.trans he
    unfold K
    exact (norm_le_norm_sub_add _ (packet X.m)).trans
      (add_le_add (ha.trans (le_add_of_nonneg_right hg)) le_rfl)
  · intro z h₀
    exact projection X (hz z h₀) ((mul_le_mul_of_nonneg_left hu (norm_nonneg X.m.Q)).trans he')
  intro z x hx
  have ha := transverse X (hv n le_rfl) x hx
  have hB : 0 < B := X.F.ratio.property
  have heq : ((X.m.a*B^3)⁻¹)^n = (B^n)^(-d) := by
    rw [X.radius,inv_pow,← Real.rpow_mul_natCast hB.le,mul_comm d,
      Real.rpow_mul hB.le,Real.rpow_natCast,Real.rpow_neg (by positivity : 0 ≤ B^n)]
  rw [heq] at ha
  refine ((move z).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (Shift.norm_le _)).trans (ha.trans ?_))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (norm_nonneg (packet X.m))) (by positivity)) (norm_nonneg _)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
