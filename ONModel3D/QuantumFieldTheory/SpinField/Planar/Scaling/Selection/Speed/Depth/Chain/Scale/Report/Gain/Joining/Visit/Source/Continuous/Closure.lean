module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Continuous.Functionals
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The vectors with continuous spatial readings form a closed subspace whenever the family of readings is uniformly bounded on the specified set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity

open Filter Module
open Letter.Period.Magnetic
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Classical Topology

variable {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ι → MvPowerSeries ι ℝ} {g : κ → (ι → ℝ) → ℝ}
    {u : (ι → ℝ) → E} {z : ι → ℝ}

variable {X : Type} [TopologicalSpace X]

def regular (L : X → E →L[ℝ] ℝ) (S : Set X) : Submodule ℝ E where
  carrier := {v | ContinuousOn (fun x => L x v) S}
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero]; exact continuousOn_const
  add_mem' := by
    intro v w hv hw
    simp only [Set.mem_ofPred_eq,map_add] at hv hw ⊢
    exact hv.add hw
  smul_mem' := by
    intro a v hv
    simp only [Set.mem_ofPred_eq,map_smul] at hv ⊢
    exact (show ContinuousOn (fun _ : X => a) S from continuousOn_const).smul hv

theorem closed (L : X → E →L[ℝ] ℝ) {S : Set X} {B : ℝ}
    (hb : ∀ x ∈ S, ∀ v, ‖L x v‖ ≤ B * ‖v‖) :
    IsClosed (regular L S : Set E) := by
  refine isClosed_of_closure_subset fun v hv => ?_
  let l := 𝓝[↑(regular L S)] v
  have hn : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hv
  have h₁ : Tendsto (fun w : E => B * ‖v-w‖) l (𝓝 0) := by
    have h : Tendsto (fun w : E => v-w) l (𝓝 (v-v)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [sub_self,norm_zero,mul_zero] using h.norm.const_mul B
  have ht : TendstoUniformlyOn (fun w x => L x w) (fun x => L x v) l S := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [h₁.eventually_lt_const hε] with w hw x hx
    rw [dist_eq_norm,← map_sub]
    exact (hb x hx _).trans_lt hw
  exact ht.continuousOn (Eventually.frequently (show ∀ᶠ w in l, w ∈ regular L S from
    self_mem_nhdsWithin))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity
end
