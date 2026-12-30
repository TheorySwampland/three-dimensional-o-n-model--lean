module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step

/-! A dense plane record is allowed a small proportion of omissions
in the large ambient box. The information estimate at one temperature
is invariant under lattice translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Arm.Opening.Guard (Flat missing)

def Dense : Prop :=
  ∀ K s ε : ℝ, 0 < s → 0 < ε → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ Eventual fun β r =>
    ∀ J U V : Finset Site, Flat J → Flat U → ((missing J 0 ⌈N*r⌉₊).card : ℝ) ≤ η * r^2 →
      (∀ x ∈ U, ‖x‖ ≤ K*r) → (∀ x ∈ U, ∀ y ∈ V, s*r ≤ ‖x - y‖) → information β J U V ≤ ε

open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Detect.Displacement.Report.Layer (marginalEntropy cmi)
open NonGaussian
variable (β : Band)

local notation "ν" => XY.freeState β

private theorem translated_mean (a : Site) {F : SpinConfiguration 2 → ℝ} (hf : Continuous F) :
    (∫ σ, F (StatisticalMechanics.shift a σ) ∂(ν).toMeasure) = ∫ σ, F σ ∂(ν).toMeasure := by
  have hm := Plane.shift_preserves β a
  have he := integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.symm

private theorem window_move (a : Site) (U : Finset Site)
    (η : Pattern 2 U) :
    windowDensity 2 (move a U) (β,ν) (movePattern 2 a U η) =
      windowDensity 2 U (β,ν) η := by
  have hc : Continuous (fun σ => conditionalDensity β U σ η) :=
    (continuous_conditionalDensity 2 U).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  rw [windowDensity_apply,windowDensity_apply,← translated_mean β a hc]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [conditionalDensity,conditionalDensity,weight_move,← integral_movePattern a U
    (QFTModel.ONModel3D.weight β (move a U) (fun x => (σ x).val))]
  simp only [weight_move]

theorem entropy_move (a : Site) (U : Finset Site) :
    marginalEntropy β ν (move a U) = marginalEntropy β ν U := by
  have hm : Continuous (fun σ => Real.log (windowDensity 2 U (β,ν) (read U σ))) :=
    ((windowDensity 2 U _).continuous.comp (continuous_read U)).log
      fun _ => (windowDensity_pos _ _ _).ne'
  rw [marginalEntropy,marginalEntropy,← translated_mean β a hm]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun σ => ?_))
  have he : read (move a U) σ = movePattern 2 a U (read U (StatisticalMechanics.shift a σ)) := by
    funext x
    obtain ⟨i,rfl⟩ := (moveIndex a U).surjective x
    rw [movePattern_apply]
    rfl
  dsimp only
  rw [he,window_move β]

private theorem unions (a : Site) (P Q : Finset Site) :
    move a (P ∪ Q) = move a P ∪ move a Q := Finset.map_union _ _

theorem translated_cmi (a : Site) (J P Q : Finset Site) :
    information β (move a J) (move a P) (move a Q) = information β J P Q := by
  simp only [information, cmi,← unions, entropy_move β]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
