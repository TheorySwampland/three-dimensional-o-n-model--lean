module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Band

/-! The pair of three-crossing events is read from one restriction
of the full two-color bond sample. No independence between the two
colors is used when taking the marginal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open MeasureTheory StatisticalMechanics Stress.Fixed.Gap
open NonGaussian (betaChi)
open Delete.Bond (restrict local_restrict critical_mass)
open Arm (BondState window)
open scoped Classical

variable {A : Finset Site}

theorem marginal (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : BondState A → Prop) :
    (Delete.Bond.law (fun _ => betaChi) μ).toMeasure.real (restrict A ⁻¹' {ω | p ω}) =
      ∑ ω : BondState A with p ω, Arm.Band.weight μ ω := by
  let S := Finset.univ.filter p
  have he : restrict A ⁻¹' {ω | p ω} = ⋃ ω ∈ S, restrict A ⁻¹' {ω} := by
    ext ξ
    simp [S]
  have hd : Set.PairwiseDisjoint ↑S (fun ω => restrict A ⁻¹' {ω}) := by
    intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun ξ hx hy => hxy
      ((show restrict A ξ = x from hx).symm.trans (show restrict A ξ = y from hy))
  rw [he,measureReal_biUnion_finset hd (fun ω _ => (local_restrict {ω}).measurable)]
  exact Finset.sum_congr rfl fun ω _ => critical_mass μ ω

theorem joint_mass (μ : ProbabilityMeasure (SpinConfiguration 2)) (t L : ℕ) :
    (Delete.Bond.law (fun _ => betaChi) μ).toMeasure.real (three t L 0 ∩ three t L 1) =
      ∑ ω : BondState (window t L) with BadSix (64*t) L ω, Arm.Band.weight μ ω := by
  rw [← marginal]
  have he : three t L 0 ∩ three t L 1 =
      restrict (window t L) ⁻¹' {ω | BadSix (64*t) L ω} := by
    ext ω
    simp only [three,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,BadSix,Fin.forall_fin_two]
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
