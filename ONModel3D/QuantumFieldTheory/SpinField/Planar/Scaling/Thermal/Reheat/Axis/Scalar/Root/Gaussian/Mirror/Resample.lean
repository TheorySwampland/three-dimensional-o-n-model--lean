module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Gradient.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Neutral.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Substitute
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm

/-! Project in a box below the mirror and then use the ordinary
second moment. Both resamplings and the final integration use the
same temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open Contact (ScalarTest project project_continuous project_depends)
open Displacement (axis InBox)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation (Normal)

local notation "Ω" => SpinConfiguration 2

variable (b : Length.Band) {X Y : Observable} {r s : ℕ}

theorem inBox (hx : Continuous X) (hs : DependsOn X (box r : Set Site)) :
    InBox (XY.freeState b) r X :=
  ⟨hx.measurable,hx.memLp_of_hasCompactSupport (.of_compactSpace _),hs⟩

private theorem reflected_left (hr : r < s) (hx : Continuous X) (hy : Continuous Y)
    (hs : DependsOn Y (box (r+1) : Set Site)) :
    (∫ σ, X σ * Y (σ ∘ axis.mirror (2*s)) ∂(XY.freeState b).toMeasure) =
      ∫ σ, project b (box r) X σ * Y (σ ∘ axis.mirror (2*s)) ∂(XY.freeState b).toMeasure := by
  have ht : Continuous (fun σ : Ω => σ ∘ axis.mirror (2*s)) :=
    continuous_pi fun _ => continuous_apply _
  refine Contact.integral_update_mul (XY.freeState_gibbs b) (box r) hx (hy.comp ht) ?_
  intro σ η
  apply hs
  intro x hx
  have hn : axis.mirror (2*s) x ∉ box r := by
    intro hu
    have h₁ := (Displacement.coord_le hx 2).2
    have h₂ := (Displacement.coord_le hu 2).2
    rw [axis_mirror_eq] at h₂
    simp only [QFTInfra.Lattice.MaximalCorrelation.axisReflection,Function.update_self] at h₂
    omega
  change fillRegion (box r) σ η (axis.mirror (2*s) x) = σ (axis.mirror (2*s) x)
  rw [fillRegion,dite_eq_right hn]

theorem resample (hr : r < s) (hx : Continuous X) (hs : DependsOn X (box r : Set Site)) :
    mirror (XY.freeState b) X s = mirror (XY.freeState b) (project b (box r) X) s := by
  let P := project b (box r) X
  let θ := fun σ : Ω => σ ∘ axis.mirror (2*s)
  have ht : Continuous θ := continuous_pi fun _ => continuous_apply _
  have hp : Continuous P := project_continuous _ _ hx
  have hps : DependsOn P (box (r+1) : Set Site) := (project_depends b _ hx hs).mono
    (Finset.coe_subset.mpr (Activation.neighborhood_box r))
  have hi (σ : Ω) : θ (θ σ) = σ := funext fun x =>
    congrArg σ (axis.mirror_involutive _ x)
  have hm := axis.mirror_preserving (Length.input b).reflected (2*s)
  have he := Construction.Transfer.invariant hm (hp.mul (hx.comp ht)).measurable
  apply (sq_eq_sq₀ (mirror_nonneg ..) (mirror_nonneg ..)).mp
  rw [mirror_sq b (inBox b hx hs) hr.le,mirror_sq b (inBox b hp hps) hr]
  refine (reflected_left b hr hx hx
    (hs.mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.le_succ r))))).trans ?_
  refine he.symm.trans ((integral_congr_ae ?_).trans (reflected_left b hr hx hp hps))
  exact .of_forall fun σ => (congrArg (fun τ => P (θ σ) * X τ) (hi σ)).trans (mul_comm _ _)

theorem square_project (hr : r < s) (hx : Continuous X) (hs : DependsOn X (box r : Set Site)) :
    mirror (XY.freeState b) X s ^ 2 ≤
      ∫ σ, project b (box r) X σ ^ 2 ∂(XY.freeState b).toMeasure := by
  let P := project b (box r) X
  let θ := fun σ : Ω => σ ∘ axis.mirror (2*s)
  have ht : Continuous θ := continuous_pi fun _ => continuous_apply _
  have hp : Continuous P := project_continuous _ _ hx
  have hps : DependsOn P (box (r+1) : Set Site) := (project_depends b _ hx hs).mono
    (Finset.coe_subset.mpr (Activation.neighborhood_box r))
  have hm := axis.mirror_preserving (Length.input b).reflected (2*s)
  have he := Construction.Transfer.invariant hm (hp.pow 2).measurable
  rw [resample b hr hx hs,mirror_sq b (inBox b hp hps) hr]
  apply le_of_sq_le_sq _ (integral_nonneg fun _ => sq_nonneg _)
  exact (FixedCenter.Large.Cylinder.sq_integral_mul_le
    (ρ := (XY.freeState b).toMeasure) hp (hp.comp ht)).trans_eq
      ((congrArg (_ * ·) he).trans (sq _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
