module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Generate

/-! Two finite angular readings have an exact common refinement.
Each refined gate is a product of its two original gates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask)
open Cross.Plane (State value agrees)

variable {S : Mask h} {m n : ℕ} (b : Bin S (Fin m)) (c : Bin S (Fin n))

def joint : Bin S (Fin (m*n)) where
  label p := finProdFinEquiv (b.label p,c.label p)
  measurable j := by
    have he : {p | finProdFinEquiv (b.label p,c.label p) = j} =
        {p | b.label p = (finProdFinEquiv.symm j).1} ∩
        {p | c.label p = (finProdFinEquiv.symm j).2} := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,← Equiv.eq_symm_apply,Prod.ext_iff]
    rw [he]
    exact (b.measurable _).inter (c.measurable _)

theorem joint_event (j : Fin (m*n)) :
    (b.joint c).event j = b.event (finProdFinEquiv.symm j).1 ∩
      c.event (finProdFinEquiv.symm j).2 := by
  ext σ
  simp only [event,cell,joint,Set.mem_preimage,Set.mem_inter_iff,Set.mem_ofPred_eq,
    ← Equiv.eq_symm_apply,Prod.ext_iff]

theorem joint_gate (j : Fin (m*n)) (x : State) :
    (b.joint c).gate j x =
      b.gate (finProdFinEquiv.symm j).1 (c.gate (finProdFinEquiv.symm j).2 x) := by
  let k := finProdFinEquiv.symm j
  apply Cross.Plane.embed.injective
  apply Lp.ext
  filter_upwards [agrees ((b.joint c).gate j x),agrees (b.gate k.1 (c.gate k.2 x)),
    (b.joint c).gate_ae j x,
    (b.gate_ae k.1 (c.gate k.2 x)).trans (Filter.EventuallyEq.indicator (c.gate_ae k.2 x))]
    with σ hv hw ha hc
  rw [hv,hw,ha,hc,joint_event]
  by_cases h₁ : σ ∈ b.event k.1 <;> by_cases h₂ : σ ∈ c.event k.2 <;>
    simp only [show finProdFinEquiv.symm j = k from rfl,Set.indicator,Set.mem_inter_iff,h₁,h₂] <;> simp

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
