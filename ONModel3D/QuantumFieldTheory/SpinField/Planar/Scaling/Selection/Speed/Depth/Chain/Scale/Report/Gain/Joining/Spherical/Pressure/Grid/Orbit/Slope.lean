module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform slope of a mesh step before restriction to a sector. The
single-cell contribution includes the cost of the empty graph subtraction. -/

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

def slope (M : Model F) (A c D B δ γ : ℝ) (b k : ℕ) :=
  max (D * (B * exp (M.toll A) * 2) * (1 + D * exp k * c))
    (2*D*exp δ*(b:ℝ)^(-γ))

namespace Step

variable (s : Step M E U n b ha k c D B p δ R Z H L C)

theorem point_bound (i : Cell (n*b)) (z : Common E) :
    ‖s.w.point i (z - s.m.read {i} z • s.m.empty)‖ ≤
      D * (B * exp (M.toll A) * 2) * (1 + D * exp k * c) * ‖z‖ := by
  have hd := s.m.positive
  have hc := zero_le_one.trans s.m.factor
  have hb := s.w.finite
  have he := s.m.scalar _ ((canvas (n*b) ha).point i)
  rw [card_singleton,Nat.cast_one,mul_one] at he
  refine ((s.w.point i).le_of_opNorm_le (s.w.unit i) _).trans ?_
  rw [mul_assoc (D * _)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [norm_smul]
  refine (add_le_add le_rfl
    (mul_le_mul ((s.m.read {i}).le_of_opNorm_le he z) s.m.small (norm_nonneg _)
      (by positivity))).trans_eq ?_
  ring

variable [CompleteSpace E]

theorem linear {γ : ℝ} (hp : M.exponent + γ ≤ p)
    (hex : (b:ℝ)^(M.exponent+γ) * Real.exp (-(1/8*(b:ℝ))) ≤ 1)
    (hl : slope M A c D B δ γ b k * (b:ℝ)^3 ≤ L-1) :
    ‖s.combine.first‖ ≤ L-1 := by
  have hd := s.m.positive
  have ht : 0 ≤ slope M A c D B δ γ b k := le_sup_of_le_right (by positivity)
  refine s.q.paired_bound s.x s.y s.a s.m s.he ht hl fun e i hi =>
    ContinuousLinearMap.opNorm_le_bound _ ht fun z => ?_
  by_cases he : i.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp he
    rw [Terms.operator_point,s.take]
    exact (s.point_bound j z).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  have hh := card_pos.mpr (active_connected _ hi).1
  have hm : 2 ≤ i.card := by omega
  have hz := s.blind i fun j h => he (h.symm ▸ card_singleton j)
  exact ((s.q.branch s.a e).multi_operator s.m hp hex (s.take i) hz hi hm z).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
