module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slot

/-! Take the square root of the actual interior density conditional
on the rim. Its Haar norm is one at every rim configuration. -/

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

namespace Gibbs

open Split (Mask Outer Rim Core Column slice separate)

variable (S : Mask h)

def outer : Test (Rim S) :=
  ⟨fun z => ∫ x, slice S (marginal h) z x ∂prior (Core S),
    continuous_integral (f := fun z x => slice S (marginal h) z x)
      (by unfold uncurry; fun_prop)⟩

theorem outer_pos (z : Outer S) : 0 < outer S z :=
  strict (slice S (marginal h) z).continuous (fun _ => marginal_pos h _)

def root : C(Outer S,Test (Core S)) :=
  ContinuousMap.curry ⟨fun p =>
    Real.sqrt (slice S (marginal h) p.1 p.2 / outer S p.1),
    ((by fun_prop : Continuous (fun p : Outer S × Config (Core S) =>
      slice S (marginal h) p.1 p.2)).div ((outer S).continuous.comp continuous_fst)
      (fun p => (outer_pos S p.1).ne')).sqrt⟩

theorem root_pos (z : Outer S) (x : Config (Core S)) : 0 < root S z x :=
  Real.sqrt_pos.mpr (div_pos (marginal_pos h _) (outer_pos S z))

theorem root_sq (z : Outer S) (x : Config (Core S)) :
    root S z x ^ 2 = slice S (marginal h) z x / outer S z :=
  Real.sq_sqrt (div_nonneg (marginal_pos h _).le (outer_pos S z).le)

theorem root_norm (z : Outer S) : ‖lift (root S z)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,FixedCenter.Large.Projection.norm_lift_sq]
  simp_rw [root_sq,integral_div]
  exact div_self (outer_pos S z).ne'

def column : Column S where
  wave z := lift (root S z)
  measurable := (lift.continuous.comp (root S).continuous).aestronglyMeasurable
  unit := root_norm S

theorem nonneg : (column S).Nonneg := by
  refine .of_forall fun z => ?_
  have he : ⇑(lift (root S z)) =ᵐ[prior (Core S)] root S z := ContinuousMap.coeFn_toLp _ _
  exact he.mono fun x hx => (root_pos S z x).le.trans_eq hx.symm

theorem conditional (f : Test (Patch h)) :
    (∫ σ, f (coord h σ) ∂vacuum) =
      ∫ z, outer S z * (∫ x, slice S f z x * root S z x ^ 2 ∂prior (Core S))
        ∂prior (Rim S) := by
  rw [law]
  refine (Split.integral S (f * marginal h)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  change slice S f z x * slice S (marginal h) z x = _
  rw [root_sq]
  have ho := outer_pos S z
  field_simp

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
