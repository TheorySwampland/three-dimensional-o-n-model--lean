module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Record
public import ONModel3D.StatisticalMechanics.CenterPlane.Factor
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
import Mathlib.Tactic.FinCases

/-! # Finite observations of the binary plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

abbrev Config := SpinConfiguration 2
abbrev Row (s : Finset Bit) := UniqueCFT.Entropy.Pattern s

def hit (x : Row s) := word ⁻¹' (cylinder x)

theorem hit_iff {x : Row s} {σ : Config} :
    σ ∈ hit x ↔ ∀ i : ↥s, word σ i = x i := funext_iff

theorem measurable_hit (x : Row s) : MeasurableSet (hit x) :=
  measurable_word (measurableSet_cylinder x)

theorem place_zero (i : Sweep.Site) : place i 0 = 0 := rfl

theorem place_inj : Function.Injective place := by
  intro i j h
  funext k
  fin_cases k
  · exact congrFun h 1
  exact congrFun h 2

def area (s : Finset Bit) := s.image fun i => place i.1

theorem in_area (i : ↥s) : place i.val.1 ∈ area s :=
  Finset.mem_image.mpr ⟨_,i.property,rfl⟩

theorem area_plane (s : Finset Bit) : (area s : Set Site) ⊆ plane 0 := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact place_zero _

theorem agree {σ τ : Config} (h : ∀ i ∈ area s, σ i = τ i) (x : Row s) :
    σ ∈ hit x ↔ τ ∈ hit x := by
  rw [hit_iff,hit_iff]
  exact forall_congr' fun i => by rw [word,word,h _ (in_area i)]

theorem observed_hit (x : Row s) : MeasurableSet[observed 2 (level 0 0)] (hit x) :=
  ⟨measurable_hit x,fun _ _ h => agree (fun _ hi => h _ (area_plane _ hi)) x⟩

theorem row_weight (ν : ProbabilityMeasure Config) (x : Row s) :
    (data ν).toMeasure.real (cylinder x) = ν.toMeasure.real (hit x) := by
  rw [data,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply measurable_word (measurableSet_cylinder x)]
  rfl

theorem entry (ν : ProbabilityMeasure Config) (x : Row s) (z : Row t) :
    (data ν).toMeasure.real (cylinder x ∩ cylinder z) = ν.toMeasure.real (hit x ∩ hit z) := by
  rw [data,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply measurable_word ((measurableSet_cylinder x).inter (measurableSet_cylinder z))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
