module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ExteriorScore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Field
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Finite continuous magnetization readings on the core, including all rotated coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Filter Critical Recovery.Smooth.Exterior QFTInfra.Foundation
open Recovery.Layer.Match Recovery.Letter.Restart.Symmetry
open Meet.Restart.Tagged.Omit
open scoped Topology Classical
open Thermal.Exclusion.Wall.Separation

variable {a : ℝ} {f : Field 2 → ℝ}

def Cylinder (a : ℝ) (f : Field 2 → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → Window (core a)) (g : (I → ℝ) → ℝ),
    Continuous g ∧ ∀ ω, f ω = g (fun i => ω (w i).val)

theorem Cylinder.compose {I : Type} [Fintype I] {F : I → Field 2 → ℝ}
    (hf : ∀ i, Cylinder a (F i)) {g : (I → ℝ) → ℝ} (hg : Continuous g) :
    Cylinder a (fun ω => g (fun i => F i ω)) := by
  choose J hJ w r hr he using hf
  refine ⟨Σ i, J i, inferInstance, fun p => w p.1 p.2,
    fun z => g (fun i => r i (fun j => z ⟨i,j⟩)),?_,?_⟩
  · exact hg.comp (continuous_pi fun i =>
      (hr i).comp (continuous_pi fun j => continuous_apply (Sigma.mk i j)))
  · exact fun ω => congrArg g (funext fun i => he i ω)

theorem Cylinder.rotate (hf : Cylinder a f) (u : Group3) :
    Cylinder a (f ∘ transform u) := by
  obtain ⟨I,hI,w,r,hr,he⟩ := hf
  refine ⟨I,hI,fun i => ⟨spatial u.1 (internal u.2 (w i).val),?_⟩,r,hr,
    fun ω => he (transform u ω)⟩
  intro x hx
  change spin u.2 ((w i).val ((point_linear u.1).symm x)) = 0
  rw [(w i).property _ ?_,map_zero]
  simpa only [core,Set.mem_ofPred_eq,LinearIsometryEquiv.norm_map] using hx

theorem Cylinder.row (hf : Cylinder a f) (ha : a < 1/2) :
    ∃ X : Sphere.Row, X.localCell ∧ ∀ ω, f ω = X.apply ω := by
  obtain ⟨I,hI,w,r,hr,he⟩ := hf
  let X : Sphere.Row :=
    { index := I × Fin (2 : ℕ+)
      color := Prod.snd
      test := fun p => projectTest (N := 2) p.2 (w p.1).val
      rule := fun z => r (fun i => ∑ j : Fin (2 : ℕ+), z (i,j))
      continuous := hr.comp (continuous_pi fun i => continuous_finsetSum _ fun j _ =>
        continuous_apply (i,j)) }
  have hv (i : X.index) (x : Point 2) (hx : 1/2 < ‖x‖) : X.test i x = 0 := by
    change projectTest (N := 2) i.2 (w i.1).val x = 0
    rw [projectTest_apply,(w i.1).property x (not_le.mpr (ha.trans hx))]
    rfl
  refine ⟨X,⟨fun i => ?_,hv⟩,fun ω => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/2)) ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun ht => hx (hv i x ht)
  · rw [he]
    apply congrArg r
    funext i
    change ω (w i).val = ∑ j : Fin (2 : ℕ+),
      ω (componentTest j (projectTest (N := 2) j (w i).val))
    rw [← map_sum,sum_component_project]

theorem Cylinder.decision (F : Decision (Window (core a))) :
    Cylinder a (Patch.exteriorTest F) :=
  ⟨Fin F.count,inferInstance,F.label,F.score,F.score.continuous,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
