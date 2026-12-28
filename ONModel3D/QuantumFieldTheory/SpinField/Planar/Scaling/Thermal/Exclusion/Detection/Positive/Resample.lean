module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Resample both squares in the physical two-point function. The
reflected distance keeps each conditioned observable independent
of the spins overwritten in the opposite square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open CenterPlane (boxMirror boxMirror_flip boxMirror_side boxMirror_closed reflect_mem_box weight_stitch)
open Critical.Cut (box_subset)
open NonGaussian (betaChi)
open scoped InnerProductSpace

open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Wall (Observable predict)
open Stress.Fixed.Construction.Displacement (coord_le)
open Mixing (reflection)

variable {h p : ℕ} {X Y : Observable}

theorem predict_depends (hh : 1 ≤ h) (hx : DependsOn X (box (2*h) : Set Site)) :
    DependsOn (predict (square h) X) (box (2*h) : Set Site) := by
  intro σ τ he
  have hf (η : Pattern 2 (square h)) (x : Site) (hx : x ∈ box (2*h)) :
      fillRegion (square h) σ η x = fillRegion (square h) τ η x := by
    by_cases h' : x ∈ square h
    · simp only [fillRegion,dite_eq_left h']
    · simp only [fillRegion,dite_eq_right h',he x hx]
  have hX (η : Pattern 2 (square h)) : X (fillRegion (square h) σ η) =
      X (fillRegion (square h) τ η) := hx (hf η)
  have hW (η : Pattern 2 (square h)) :
      QFTModel.ONModel3D.weight betaChi (square h) (fun x => (σ x).val) η =
      QFTModel.ONModel3D.weight betaChi (square h) (fun x => (τ x).val) η := by
    rw [weight_fill,weight_fill]
    refine congrArg Real.exp (congrArg (betaChi * ·) (Finset.sum_congr rfl ?_))
    intro e hmem
    have hh' := endpoints_mem (incident_mono (show square h ⊆ box h from
      Finset.filter_subset _ _) hmem)
    have hu := (Critical.Activation.neighborhood_box h).trans
      (box_subset (show h+1 ≤ 2*h by omega))
    change ⟪(fillRegion (square h) σ η e.1).val, (fillRegion (square h) σ η (target e)).val⟫_ℝ =
      ⟪(fillRegion (square h) τ η e.1).val, (fillRegion (square h) τ η (target e)).val⟫_ℝ
    rw [hf _ _ (hu hh'.1), hf _ _ (hu hh'.2)]
  change resample betaChi (square h) X σ = resample betaChi (square h) X τ
  simp only [resample,finiteExpectation,hW,hX]

private theorem left (X : Observable) (hp : 2*h < p)
    (hy : DependsOn Y (box (2*h) : Set Site)) :
    reflection X Y p = reflection (predict (square h) X) Y p := by
  have hc : Continuous (fun σ : SpinConfiguration 2 => Y (σ ∘ axisReflection 2 (2*p))) :=
    Y.continuous.comp (continuous_pi fun x => continuous_apply _)
  refine Wall.pull X hc.measurable ?_
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  intro σ τ he
  refine hy fun x hx => he _ ?_
  intro hz
  have hu := (coord_le hx 2).2
  have hv : axisReflection 2 (2*p) x 2 = 0 := (Finset.mem_filter.mp hz).2
  simp only [axisReflection,update_self] at hv
  omega

theorem reflected (hh : 1 ≤ h) (hp : 2*h < p)
    (hx : DependsOn X (box (2*h) : Set Site)) :
    reflection X X p = reflection (predict (square h) X) (predict (square h) X) p := by
  refine (left X hp hx).trans ?_
  have he : reflection (predict (square h) X) X p =
      reflection X (predict (square h) X) p :=
    Stress.Fixed.Shell.flip_swap NonGaussian.Threshold.free_at_chi _ _
      (.of_continuous (predict (square h) X).continuous) (.of_continuous X.continuous)
  exact he.trans (left X hp (predict_depends hh hx))

theorem project_fill (h : ℕ) (σ : SpinConfiguration 2) (x : Config ↥(square h)) :
    project h (fillRegion (square h) σ x) = overwrite (embed h) (project h σ) x := by
  funext u
  by_cases hu : u ∈ Set.range (embed h)
  · obtain ⟨v,rfl⟩ := hu
    rw [overwrite_at]
    change fillRegion (square h) σ x v.val = x v
    rw [fillRegion,dite_eq_left v.property]
  · have hv : u.val ∉ square h := fun h' => hu ⟨⟨u.val,h'⟩,Subtype.ext rfl⟩
    rw [overwrite_outside _ _ _ hu]
    change fillRegion (square h) σ x u.val = σ u.val
    rw [fillRegion,dite_eq_right hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
