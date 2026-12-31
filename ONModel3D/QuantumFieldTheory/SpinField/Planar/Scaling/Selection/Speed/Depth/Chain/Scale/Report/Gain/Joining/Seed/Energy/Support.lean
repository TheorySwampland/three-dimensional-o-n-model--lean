module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Bound

/-! Uniform locality of the unweighted mixed difference. The unit
sensor specializes the support calculation for the actual load. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory

open Finset
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {L n : ℕ} {T : Finset Site}

private def unitSensor (L : ℕ) : Sensor Unit 0 L where
  read _ _ := { mass := fun _ => 1, positive := fun _ => zero_lt_one, total := by simp }
  measurable _ _ := measurable_const
  support _ _ _ _ _ := rfl

theorem local_log (L : ℕ) (h : T ⊆ box n) :
    DependsOn (logZ (region 0 L T)) (region 0 L (box (n+1)) : Set Site) := by
  have he : logZ (region 0 L T) = load (unitSensor L) (fun _ => ()) T := by
    funext σ
    rw [logZ_total,load]
    have hv : Carrier.chance (unitSensor L) (fun _ => ()) T = fun _ => 1 := by
      funext τ
      simp only [Carrier.chance,unitSensor,prod_const_one]
    rw [hv]
  rw [he]
  refine (load_depends ..).mono ?_
  rintro j ⟨i,hi,hj⟩
  refine Block.mem_region.mpr ((box_mem_iff _ _).mpr fun k => ?_)
  have := (box_mem_iff _ _).mp (h hi) k
  have := hj k
  omega

theorem local_mixed (L : ℕ) (h : T ⊆ box n) (K J : Finset Site) :
    DependsOn (mixed (region 0 L T) (region 0 L K) (region 0 L J))
      (region 0 L (box (n+1)) : Set Site) := by
  intro σ τ he
  have ha (S : Finset Site) : logZ (region 0 L T \ region 0 L S) σ =
      logZ (region 0 L T \ region 0 L S) τ := by
    rw [← region_sdiff]
    exact local_log L (sdiff_subset.trans h) he
  simp only [mixed,← region_union,local_log L h he,ha K,ha J,ha (K ∪ J)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
