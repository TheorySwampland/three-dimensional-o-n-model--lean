module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Map
public import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Testing a uniformly bounded family on the generators of a
closed subspace suffices for convergence throughout the subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Filter Stress.Shear.Net.Packet
open scoped Topology

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ι → H} {S : Submodule ℝ H}

theorem extend (hs : S = (Submodule.span ℝ (Set.range f)).topologicalClosure)
    {U : ℕ → H →L[ℝ] ℝ} {V : H →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, ∀ x ∈ S, ‖U n x‖ ≤ C * ‖x‖)
    (h : ∀ i, Tendsto (fun n => U n (f i)) atTop (𝓝 (V (f i))))
    {x : H} (hx : x ∈ S) : Tendsto (fun n => U n x) atTop (𝓝 (V x)) := by
  let T := fun n => (U n).comp S.subtypeL
  have ht : Equicontinuous (fun n => ⇑(T n)) := by
    intro y
    refine Metric.equicontinuousAt_iff.mpr fun ε he => ⟨ε/(C+1),by positivity,?_⟩
    intro z hz n
    rw [dist_eq_norm,← map_sub]
    refine (show ‖T n (y-z)‖ ≤ C * ‖y-z‖ from hb n _ (y-z).property).trans_lt ?_
    rw [← dist_eq_norm,dist_comm]
    have hh := (lt_div_iff₀ (by positivity : 0<C+1)).mp hz
    linarith only [hh,dist_nonneg (x := z) (y := y)]
  refine (inclusion_dense hs).induction_on
    (p := fun z => Tendsto (fun n => T n z) atTop (𝓝 (V z.val))) (⟨x,hx⟩ : S)
    (ht.isClosed_setOfPred_tendsto (l := atTop) (f := V.comp S.subtypeL)
      (V.comp S.subtypeL).continuous) ?_
  intro p
  change Tendsto (fun n => U n (Finsupp.linearCombination ℝ f p)) atTop
    (𝓝 (V (Finsupp.linearCombination ℝ f p)))
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  exact tendsto_finsetSum _ fun i _ => (h i).const_smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
