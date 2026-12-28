module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Coefficient
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Pass to limits at both levels to identify the actual lattice
indicator on a dense set of magnetic vectors. -/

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

open Split (Mask Core Rim Base Outer rim separate trial readings radial density)
open Cross.Plane (State value agrees)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

theorem fiber_gate (hh : 1 ≤ h) (G : readings) :
    ∀ᵐ p ∂Split.law S, ∀ᵐ x ∂prior (Core S),
      rim S hh (b.gate j (trial h G.val)) p x =
        (b.region p.2 j).indicator (rim S hh (trial h G.val) p) x := by
  obtain ⟨f,hb,hv,hh'⟩ := b.bridge j
  have hc := ((rim S hh).continuous.tendsto _).comp (b.gate_limit j G.val hb hv)
  obtain ⟨l,hl,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hc).exists_seq_tendsto_ae
  filter_upwards [ht,b.branch_limit j hh',
    ae_all_iff.mpr (fun n => product_coefficient S hh G (f n))] with p hp he hf
  obtain ⟨k,hk,hx⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  filter_upwards [hx,he,ae_all_iff.mpr hf] with x h₁ h₂ h₃
  have hm := (h₂.comp (hl.tendsto_atTop.comp hk.tendsto_atTop)).mul_const
    (rim S hh (trial h G.val) p x)
  have he := tendsto_nhds_unique h₁ (hm.congr (fun n => (h₃ (l (k n))).symm))
  refine he.trans ?_
  simp only [mark,cell,Set.indicator,Set.mem_preimage,Homeomorph.apply_symm_apply,
    Set.mem_ofPred_eq,region]
  by_cases ht : b.label (p.2,x) = j <;> simp [ht]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
