module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Rotation

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A weak angular derivative against point words is the strong derivative
of the rotation orbit. This follows by integrating the weak equation and
using density, without assuming the domain of a closed generator. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

def Tangent (i j : Fin 3) (x y : Space G Δ) : Prop :=
  ∀ p : Raw, ⟪y,lift G Δ p⟫_ℝ = -⟪x,M₀ G Δ i j p⟫_ℝ

theorem Tangent.scalar (h : Tangent i j x y) (hc : G.IsConformal (fun _ => Δ))
    (hij : i ≠ j) (p : Raw) (t : ℝ) :
    HasDerivAt (fun s => ⟪lift G Δ p,turn G Δ i j s x⟫_ℝ)
      ⟪lift G Δ p,turn G Δ i j t y⟫_ℝ t := by
  obtain ⟨q,hq⟩ := turn_raw hc hij (-t) p
  have hd := (turn_deriv_lift hc hij q).scomp_of_eq t
    ((hasDerivAt_id' t).const_sub t) (by simp)
  have he := (hasDerivAt_const t x).inner ℝ hd
  rw [inner_zero_left,add_zero,neg_smul,one_smul,inner_neg_right,← h q,hq,
    ← turn_adjoint hc hij,real_inner_comm] at he
  refine he.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [← turn_add hc hij,show t-s + -t = -s by ring,
    ← turn_adjoint hc hij,real_inner_comm]

theorem Tangent.integral (h : Tangent i j x y) (hc : G.IsConformal (fun _ => Δ))
    (hij : i ≠ j) (t : ℝ) :
    (∫ s in (0:ℝ)..t, turn G Δ i j s y) = turn G Δ i j t x - x := by
  apply inner_lift_ext
  intro p
  let L := innerSL ℝ (lift G Δ p)
  have hd := turn_continuous hc hij y
  have hs := L.intervalIntegral_comp_comm (hd.intervalIntegrable 0 t (μ := volume))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => h.scalar hc hij p s) ((continuous_const.inner hd).intervalIntegrable 0 t)
  rw [turn_zero hc hij] at he
  rw [real_inner_comm,real_inner_comm (lift G Δ p) (turn G Δ i j t x - x), inner_sub_right]
  exact hs.symm.trans he

theorem Tangent.derivative (h : Tangent i j x y) (hc : G.IsConformal (fun _ => Δ))
    (hij : i ≠ j) : HasDerivAt (fun s => turn G Δ i j s x) y 0 := by
  have hd := turn_continuous hc hij y
  have he := intervalIntegral.integral_hasDerivAt_right
    (hd.intervalIntegrable 0 0) hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  rw [turn_zero hc hij] at he
  refine (he.add_const x).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [h.integral hc hij s,sub_add_cancel]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
