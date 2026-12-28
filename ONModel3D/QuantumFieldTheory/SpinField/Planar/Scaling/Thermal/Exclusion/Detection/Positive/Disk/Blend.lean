module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Side

/-! A finite partition inside the square with continuous
exterior coefficients. The same operator multiplies the original
angular state and prepares the corresponding conditional columns. -/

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

variable [Fintype J] (U : J → Exterior h)

def index (σ : SpinConfiguration 2) := b.label (separate S (coord h σ))

def sample (σ : SpinConfiguration 2) : ℝ := (U (b.index σ)).val σ

def blend (x : State) : State := ∑ j, outside (U j) (b.gate j x)

theorem blend_ae (x : State) :
    ⇑(Cross.Plane.embed (b.blend U x)) =ᵐ[vacuum] b.sample U * ⇑(Cross.Plane.embed x) := by
  rw [blend,map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j => Cross.Plane.embed (outside (U j) (b.gate j x))),
    ae_all_iff.mpr (fun j => outside_ae (U j) (b.gate j x)),
    ae_all_iff.mpr (fun j => b.gate_ae j x),agrees x] with σ he hu hv hw
  rw [he,Pi.mul_apply,hw,Finset.sum_eq_single (b.index σ)]
  · rw [hu,Pi.mul_apply,hv,Set.indicator_of_mem (show σ ∈ b.event (b.index σ) from rfl)]
    rfl
  · intro j _ hj
    rw [hu,Pi.mul_apply,hv,Set.indicator_of_notMem
      (show σ ∉ b.event j from fun hh => hj (Eq.symm hh)),mul_zero]
  simp

theorem blend_rim (hh : 1 ≤ h) :
    ∀ᵐ p ∂Split.law S, rim S hh (b.blend U ((column S).reference hh)) p =
      b.sum (fun j => (U j).val p.1 * (column S).amplitude hh p) p.2 := by
  let v := (column S).reference hh
  have hp (j : J) : ∀ᵐ p ∂Split.law S, rim S hh (b.gate j v) p =
      (column S).amplitude hh p • b.piece p.2 j := by
    rw [show b.gate j v = b.raw hh j origin from (b.compose j hh origin).symm]
    exact b.raw_ae hh j origin
  rw [blend,map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j => rim S hh (outside (U j) (b.gate j v))),
    ae_all_iff.mpr (fun j => outside_rim (U j) S hh (b.gate j v)),ae_all_iff.mpr hp]
      with p he hu hv
  rw [he,sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hu,hv,smul_smul]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
