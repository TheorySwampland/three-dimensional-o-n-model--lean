module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Stencil

/-! Read the same template as a finite list of point words. Inversion and leg units supply continuous coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Mark (Book)
open Stress.Insertion.Radial (energy energy_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ}


open Filter
open scoped Topology

def mass (δ : ℝ) (x : Label) (τ : Spacing) := energy δ x.val.length τ.val

def reflected (δ : ℝ) (x : Label) (τ : Spacing) := mass δ x τ * x.val.scale δ

theorem mass_pos (δ : ℝ) (x : Label) (τ : Spacing) : 0 < mass δ x τ :=
  energy_pos _ _ τ.property

theorem reflected_pos (δ : ℝ) (x : Label) (τ : Spacing) : 0 < reflected δ x τ :=
  mul_pos (mass_pos _ _ _) (x.val.scale_pos δ)

theorem mass_continuous (x : Label) (τ : Spacing) : Continuous fun δ => mass δ x τ := by
  exact (continuous_const.rpow continuous_id (fun _ => Or.inl τ.property.ne')).pow _

theorem reflected_continuous (x : Label) (τ : Spacing) :
    Continuous fun δ => reflected δ x τ := by
  refine (mass_continuous x τ).mul ?_
  exact continuous_finsetProd _ fun i _ => continuous_const.rpow
    (continuous_const.mul continuous_id) (fun _ => Or.inl (Stress.Geometry.radius_pos
      (x.val.nonzero i)).ne')

namespace Layout

variable (q : Layout F) (δ : ℝ)

def inward (i : κ) (j : Fin F.ends.count) : ℝ :=
  F.ends.right i j * mass δ (q.low j) F.ends.unit

def outward (i : κ) (j : Fin F.ends.count) : ℝ :=
  F.ends.left i j * reflected δ (q.high j) F.ends.unit

def c : κ → Combination := Perturb.list q.low (q.inward δ)

def d : κ → Combination := Perturb.list q.high (q.outward δ)

theorem inward_continuous (i : κ) (j : Fin F.ends.count) :
    Continuous fun r => q.inward r i j := continuous_const.mul (mass_continuous _ _)

theorem outward_continuous (i : κ) (j : Fin F.ends.count) :
    Continuous fun r => q.outward r i j := continuous_const.mul (reflected_continuous _ _)

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
