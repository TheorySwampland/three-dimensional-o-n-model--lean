module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Stable
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-! # Continuity of heat-shifted sections and their closed span -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set Complex
open scoped Topology InnerProductSpace ComplexConjugate NNReal

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

theorem continuous_seed_of_bound (t : ℝ) (ht : 0 < t) (x : sections E)
    (hl : ∀ i (z w : ℂ), t ≤ z.im → t ≤ w.im → ‖D.T i z - D.T i w‖ ≤ (2/t)*‖z-w‖) :
    ContinuousOn (fun z => D.evolution U (z+t*I) (vector U x)) {z : ℂ | 0 ≤ z.im} := by
  let K : ℝ≥0 := ⟨(2/t)*‖vector U x‖,by positivity⟩
  apply LipschitzOnWith.continuousOn (K := K)
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  have hi : t ≤ (z+t*I).im := by simpa using (show 0 ≤ z.im from hz)
  have hj : t ≤ (w+t*I).im := by simpa using (show 0 ≤ w.im from hw)
  simp only [D.evolution_vector,dist_eq_norm,← map_sub]
  change _ ≤ (2/t)*‖vector U x‖*‖z-w‖
  rw [mul_right_comm (2/t)]
  apply le_of_tendsto_of_tendsto (norm_vector U _) ((norm_vector U x).const_mul _)
  refine .of_forall fun i => ?_
  have hm := hl i _ _ hi hj
  rw [add_sub_add_right_eq_sub] at hm
  change ‖(D.time (z+t*I)).val i (x.val i) - (D.time (w+t*I)).val i (x.val i)‖ ≤ _
  rw [D.time_apply (ht.le.trans hi),D.time_apply (ht.le.trans hj)]
  exact ((D.T i (z+t*I) - D.T i (w+t*I)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
