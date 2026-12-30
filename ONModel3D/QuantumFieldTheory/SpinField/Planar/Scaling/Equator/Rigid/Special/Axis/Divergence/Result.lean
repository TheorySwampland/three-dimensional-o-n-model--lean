module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Primary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Law

/-! One physical stress response detects the primary laws and has a
divergence spectrum on every realizing grid. Hence the quiet centres
of the critical state are primary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh
open Loop.Time
open Selection.Speed (spacing)
open Selection.Network.Eliminate.Origin.Cap.Traction (moves_of_uniform)
open Pair.Physical (value)
open Equator.Quiet (centres width)

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

/-- A primary detector with a physical divergence spectrum at every cluster law. -/
theorem critical_response :
    ∃ R : FieldLaw 2 → ℝ, ContinuousOn R (clusterLaws ν S p) ∧
      (∀ Q ∈ clusterLaws ν S p, 0 ≤ R Q ∧ (R Q = 0 ↔ Q ∈ primaryLaws ν S p)) ∧
      ∀ Q ∈ clusterLaws ν S p, Diverges hν hS p R Q := by
  obtain ⟨k,hk,D,α,κ,A,ξ,_,hq,hA,hsmall,_,_,⟨γ,c,H,β,P,hr,hU,hc,hpl,hβ,hP,hu⟩,_,hs⟩ :=
    Pair.Physical.primary_with_root hν
  let W := Grid.Window.standard k hk
  let Y := Grid.heights k D
  have hk₁ := (by norm_num : (1:ℝ) ≤ 4).trans hk
  let R := value W Y k hk₁ A
  have hM := moves_of_uniform hν hk hc hpl hq hA hsmall hβ hP hu hU hr
  have hdet (j : Fin 3) : ContinuousOn (R j) (clusterLaws ν S p) ∧
      ∀ Q ∈ clusterLaws ν S p, 0 ≤ R j Q ∧ (R j Q = 0 ↔ Q ∈ primaryLaws ν S p) := by
    obtain ⟨_,_,_,_,hs'⟩ := hs j
    obtain ⟨_,_,ht⟩ := hs' hS hp
    obtain ⟨_,_,_,_,hcont,hzero,_⟩ := ht.exists
    exact ⟨hcont,hzero⟩
  exact ⟨R 0,(hdet 0).1,(hdet 0).2,fun _ hQ =>
    physical_diverges (W := W) (Y := Y) hν hS hp hk hA hq hU hr hM (fun j => (hdet j).1) hQ⟩

/-- All quiet centres of the critical magnetic trajectory are primary laws. -/
theorem critical_primary {α b c γ C : ℝ} {T : ℕ → ℝ}
    (hr : Ready (Plane.entropy ν) α b c T C γ) :
    centres (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (Loop.Time.potential (Plane.entropy ν) α b) c) T (width 2048) ⊆
        primaryLaws ν S p := by
  obtain ⟨R,hc,hz,hd⟩ := critical_response hν hS hp
  exact critical_centres hν hS hp hr hc hz hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
