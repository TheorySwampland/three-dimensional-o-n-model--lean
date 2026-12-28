module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Endpoints
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Sample

/-! The angular realization of a finite readout preserves its mean
and its central symmetry. In the two cubes the exterior bonds see
only the respective walls. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cube

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open WallGate

variable {Ω A T : Finset Site} {r : ℕ} {x : Site} {F : Observable}

theorem average (o : ↥Ω) (hF : Continuous F) (hf : DependsOn F (Ω : Set Site)) :
    (∫ z, sample Ω F z * induced betaChi o Ω z ∂XY.product ↥Ω) /
      (∫ z, induced betaChi o Ω z ∂XY.product ↥Ω) =
    ∫ σ, F σ ∂(XY.freeLaw betaChi Ω).toMeasure :=
  Rotation.free_average o hF hf

theorem even (hf : DependsOn F (Ω : Set Site))
    (he : ∀ σ, F (rotateConfig (XY.spinMul (-1)) σ) = F σ) (z : ↥Ω → Circle) :
    sample Ω F (-z) = sample Ω F z := by
  apply Displacement.Even.sample_rotate hf (XY.spinMul (-1)) he
  intro i
  rw [XY.point_rotate, Homeomorph.apply_symm_apply, neg_one_mul]
  rfl

theorem boundary (o : ↥Ω) (hr : 1 ≤ r) (_ha : move x (box r) ⊆ Ω) :
    Uncolored.Boundary (region Ω (move x (box r))) (first o) (last o)
      (XY.freeCoupling betaChi Ω Ω) (region Ω (move x (cubeWall r))) := by
  intro e he hc
  have hu : e.val.1 ∈ Ω ∧ target e.val ∈ Ω := of_not_not fun h => he (ite_eq_right h)
  simp only [mem_region,first,last,Uncolored.index_val o hu.1,
    Uncolored.index_val o hu.2] at hc ⊢
  have hd := Band.Bridge.norm_step e.val
  constructor
  · intro h
    by_contra hg
    exact hc ⟨h,Tail.stay hr h hg hd⟩
  intro h
  by_contra hg
  exact hc ⟨Tail.stay hr h hg (by rw [dist_comm]; exact hd),h⟩

theorem separate (o : ↥Ω) (_ha : A ⊆ Ω) (_ht : T ⊆ Ω)
    (hd : Disjoint (neighborhood A) T) (_hd' : Disjoint (neighborhood T) A) :
    Affinity.Separate (region Ω A) (region Ω T) (first o) (last o)
      (XY.freeCoupling betaChi Ω Ω) := by
  intro e he
  have hu : e.val.1 ∈ Ω ∧ target e.val ∈ Ω := of_not_not fun h => he (ite_eq_right h)
  simp only [mem_region,first,last,Uncolored.index_val o hu.1,Uncolored.index_val o hu.2]
  by_cases h : e.val ∈ incidentBonds A
  · obtain ⟨hs,hf⟩ := endpoints_mem h
    exact Or.inr ⟨Finset.disjoint_left.mp hd hs,Finset.disjoint_left.mp hd hf⟩
  exact Or.inl (not_or.mp (mt mem_incident.mpr h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cube
