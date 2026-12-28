module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Replace

/-! The reset of a continuous magnetic trial has a continuous
representative on the actual lattice. It is obtained by taking the
Haar norm on each core and inserting the true conditional root. -/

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

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

def companion (F : Observable) : Observable :=
  ⟨fun σ => ‖lift (radial S F (retain S σ))‖ * root S (view S σ).1 (view S σ).2,
    (lift.continuous.comp ((radial S F).continuous.comp (retain S).continuous)).norm.mul
      (((root S).continuous.comp (view S).continuous.fst).eval (view S).continuous.snd)⟩

theorem companion_nonneg (F : Observable) (σ : SpinConfiguration 2) : 0 ≤ companion S F σ :=
  mul_nonneg (norm_nonneg _) (root_pos S _ _).le

theorem companion_on_plane {F : Observable} (hf : DependsOn F (plane 0)) :
    DependsOn (companion S F) (plane 0) := by
  intro σ τ he
  have hv : view S σ = view S τ := congrArg (separate S) (Bin.coord_depends h he)
  have hr : radial S F (retain S σ) = radial S F (retain S τ) := radial_on_plane S hf he
  simp only [companion,ContinuousMap.coe_mk,hv,hr]

theorem companion_paste (F : Observable) (p : Base S) (x : Config (Core S)) :
    companion S F (paste S (p,x)) = ‖lift (radial S F p)‖ * root S p.2 x := by
  simp only [companion,ContinuousMap.coe_mk,view_paste,radial_replace]

theorem comparison (hh : 1 ≤ h) {F : Observable} (hf : DependsOn F (plane 0)) :
    rim S hh (trial h (companion S F)) = reset S (rim S hh (trial h F)) := by
  rw [Split.identify S hh (companion_on_plane S hf),Split.identify S hh hf]
  apply Lp.ext
  filter_upwards [Split.profile_ae S (companion S F),Split.profile_ae S F,
    reset_ae S (Split.profile S F)] with p ha hb hc
  have he : radial S (companion S F) p = ‖lift (radial S F p)‖ • root S p.2 :=
    ContinuousMap.ext (companion_paste S F p)
  have hd : 0 ≤ density S p := Real.sqrt_nonneg _
  rw [ha,hc,hb,he,map_smul,smul_smul,norm_smul,Real.norm_of_nonneg hd]
  rfl

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
