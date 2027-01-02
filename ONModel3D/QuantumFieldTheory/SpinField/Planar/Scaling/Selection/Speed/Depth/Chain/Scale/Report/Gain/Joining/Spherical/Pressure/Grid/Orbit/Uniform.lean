module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Slope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The measured singleton cost is independent of the block ratio.
Only higher columns use the large reweighting factor. This is what
allows the full slope to grow at most cubically in the ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 140000
open Real (exp)
open Filter
variable {γ : ℝ}

def diagonal (M : Model F) (A c D : ℝ) (k : ℕ) :=
  D * (1 * exp (M.toll A) * 2) * (1 + D * exp k * c)

def coefficient (M : Model F) (A c D δ : ℝ) (k : ℕ) :=
  max (max 3 (15*D)) (max (diagonal M A c D k) (2*D*exp δ))

theorem lower (M : Model F) (A c D δ : ℝ) (k : ℕ) :
    3 ≤ coefficient M A c D δ k :=
  (le_max_left ..).trans (le_max_left ..)

namespace Step

variable (s : Step M E U n b ha k c D B p δ R Z H L C)

theorem diagonal_bound (i : Cell (n*b))
    (hi : ‖s.w.point i‖ ≤ D * (1 * exp (M.toll A) * 2)) (z : Spherical.Projection.Carrier.Common E) :
    ‖s.w.point i (z - s.m.read {i} z • s.m.empty)‖ ≤ diagonal M A c D k * ‖z‖ := by
  have hd := s.m.positive
  have he := s.m.scalar _ ((canvas (n*b) ha).point i)
  rw [card_singleton,Nat.cast_one,mul_one] at he
  refine ((s.w.point i).le_of_opNorm_le hi _).trans ?_
  rw [diagonal,mul_assoc (D * _)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [norm_smul]
  refine (add_le_add le_rfl
    (mul_le_mul ((s.m.read {i}).le_of_opNorm_le he z) s.m.small (norm_nonneg _)
      (by positivity))).trans_eq ?_
  ring

variable [CompleteSpace E]

theorem uniform (hγ : 0 ≤ γ) (hp : M.exponent+γ ≤ p)
    (hex : (b:ℝ)^(M.exponent+γ) * exp (-(1/8*(b:ℝ))) ≤ 1)
    (hh : ∀ i, ‖s.w.point i‖ ≤ D * (1 * exp (M.toll A) * 2))
    (hl : coefficient M A c D δ k * (b:ℝ)^3 + 1 ≤ L) :
    ‖s.combine.first‖ ≤ L-1 := by
  have hd := s.m.positive
  have ht : 0 ≤ coefficient M A c D δ k := (by norm_num : (0:ℝ) ≤ 3).trans (lower ..)
  refine s.q.paired_bound s.x s.y s.a s.m s.he ht (le_sub_iff_add_le.mpr hl) fun e i hi =>
    ContinuousLinearMap.opNorm_le_bound _ ht fun z => ?_
  by_cases he : i.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp he
    rw [Terms.operator_point,s.take]
    exact (s.diagonal_bound j (hh j) z).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (norm_nonneg _))
  have hs := card_pos.mpr (active_connected _ hi).1
  have hm : 2 ≤ i.card := by omega
  have hz := s.blind i fun j h => he (h.symm ▸ card_singleton j)
  have hr : (b:ℝ)^(-γ) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (base s.w) (neg_nonpos.mpr hγ)).trans_eq (Real.rpow_zero _)
  exact ((s.q.branch s.a e).multi_operator s.m hp hex (s.take i) hz hi hm z).trans
    (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) hr).trans
      ((le_max_right ..).trans (le_max_right ..))) (norm_nonneg _))

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
