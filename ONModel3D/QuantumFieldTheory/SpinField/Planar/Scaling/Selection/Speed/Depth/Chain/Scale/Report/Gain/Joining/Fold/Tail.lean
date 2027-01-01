module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Gather
import Mathlib.Tactic.Ring

/-! The rate table has a full half-weight of slack after the lag
readings have been put into their bounded sequence space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "W" => X →L[ℝ] X
local notation "C" => Flow.Column X K
local notation "Y" => Flow.Seq (Flow.Column X K)

variable {l : Filter ℕ} {w : ℕ → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {c : ℝ} {D : Family ℕ X E} {J : ℕ → ℕ}
    {U : Family ℕ X (Flow.Column X K)} {V : Family ℕ X (Flow.Seq (Flow.Column X K))}

def partial_arm (m : ℕ → E →L[ℝ] K →L[ℝ] K) (j : ℕ) (d : E) (v : Y) : C :=
  ∑ n ∈ Finset.range j, (m n d).comp (v n)

variable [CompleteSpace K]

theorem arm_tail (hm : ∀ n, ‖m n‖ ≤ (1/2:ℝ)^n*c)
    (hc : Summable (fun n : ℕ => (1/2:ℝ)^n*c)) (j : ℕ) (d : E) (v : Y) :
    ‖Flow.gather hm hc d v - partial_arm m j d v‖ ≤
      2*c*((1/2:ℝ)^j*(‖d‖*‖v‖)) := by
  have hs := Flow.gather_summable hm hc d v
  rw [← (Flow.gather_apply hm hc d v).tsum_eq,← hs.sum_add_tsum_nat_add j,
    partial_arm,add_sub_cancel_left]
  refine (tsum_of_norm_bounded (hasSum_geometric_two.mul_right
    ((1/2:ℝ)^j*c*(‖d‖*‖v‖))) ?_).trans_eq (by ring)
  intro n
  exact (Flow.gather_bound hm d v (n+j)).trans_eq (by rw [pow_add]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
