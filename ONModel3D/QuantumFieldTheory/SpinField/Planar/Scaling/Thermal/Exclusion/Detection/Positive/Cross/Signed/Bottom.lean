module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Physical

/-! To find a nonzero bottom coefficient, it is enough to prepare a
total family before projection onto a charge. No density in the
positive cone of each projected sector is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution SimpleBottom)
open Selection.Threshold (Fiber)

variable {P : Fiber} {χ : P.Charge} {x : Resolution P}

theorem detects {S : Set P.E}
    (h : P.ground χ ∈ (Submodule.span ℝ S).topologicalClosure) :
    ∃ v ∈ S, ⟪P.project χ v,P.ground χ⟫_ℝ ≠ 0 := by
  by_contra! he
  let T := innerSL ℝ (P.ground χ)
  have hs : Submodule.span ℝ S ≤ LinearMap.ker T.toLinearMap := by
    refine Submodule.span_le.mpr fun v hv => ?_
    change ⟪P.ground χ,v⟫_ℝ = 0
    rw [real_inner_comm,← P.pairing,he v hv]
  have hz : P.ground χ ∈ LinearMap.ker T.toLinearMap :=
    closure_minimal (show (Submodule.span ℝ S : Set P.E) ⊆ _ from hs)
      T.isClosed_ker h
  have hg : ⟪P.ground χ,P.ground χ⟫_ℝ = 0 := hz
  exact P.ground_ne χ (inner_self_eq_zero.mp hg)

theorem bottom (hs : SimpleBottom P χ) (hx : P.project χ (x.state 0) = x.state 0) :
    x.mode (P.bottom χ) = ⟪x.state 0,P.ground χ⟫_ℝ • P.ground χ := by
  obtain ⟨c,hc⟩ := hs _ (x.eigen _) (x.own hx _)
  have ht : HasSum (fun e => ⟪P.ground χ,x.mode e⟫_ℝ) ⟪P.ground χ,x.state 0⟫_ℝ :=
    (innerSL ℝ (P.ground χ)).hasSum (x.component hx).initial
  have hu := ht.unique (hasSum_single (P.bottom χ)
    (fun e he => Mixing.distinct (P.eigen χ) (x.eigen e) he.symm))
  rw [hc,real_inner_smul_right,real_inner_self_eq_norm_sq,P.unit,one_pow,mul_one,
    real_inner_comm] at hu
  rw [hc,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed
end
