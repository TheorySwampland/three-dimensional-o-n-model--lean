module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-! A local bound in operator norm lets strong convergence pass from
a generating set to its closed linear span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter Topology

theorem on_span {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X : Type*} {l : Filter X} {S : Set H}
    (A : X → H →L[ℝ] H) (T : H →L[ℝ] H) {C : ℝ}
    (hC : ∀ᶠ i in l, ‖A i‖ ≤ C)
    (h : ∀ y ∈ S, Tendsto (fun i => A i y) l (𝓝 (T y)))
    {x : H} (hx : x ∈ (Submodule.span ℝ S).topologicalClosure) :
    Tendsto (fun i => A i x) l (𝓝 (T x)) := by
  have hv (y : H) (hy : y ∈ Submodule.span ℝ S) :
      Tendsto (fun i => A i y) l (𝓝 (T y)) := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simpa only [map_zero] using
        (tendsto_const_nhds (x := (0 : H)) (f := l))
    | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
    | smul r y _ hy => simpa only [map_smul] using hy.const_smul r
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := |C| + ‖T‖ + 1
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2 / M) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hm,mul_comm] at hxy
  filter_upwards [hC,(Metric.tendsto_nhds.mp (hv y hy)) (ε / 2) (half_pos hε)] with i hi ht
  rw [dist_eq_norm] at ht ⊢
  have hb : ‖A i - T‖ ≤ M := (norm_sub_le _ _).trans (by
    unfold M
    linarith only [hi,le_abs_self C])
  rw [show A i x - T x = (A i - T) (x - y) + (A i y - T y) by
    rw [sub_apply,map_sub,map_sub]
    abel]
  refine (norm_add_le _ _).trans_lt ?_
  have he := (A i - T).le_of_opNorm_le hb (x - y)
  linarith only [he,hxy,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
