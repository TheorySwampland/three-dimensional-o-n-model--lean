module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Limit

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Filter Matrix MeasureTheory UniqueCFT.Entropy
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open scoped Topology

/-- The exact action of a fixed finite digit matrix on the original wave box. -/
def act (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) (p : Index) :
    Wave.Layer p →L[ℂ] Wave.Layer p :=
  if hs : s ⊆ Patch.total p then Wave.onRegion hs M else 0

theorem act_of_subset {s : Finset Bit} (M : Matrix (Row s) (Row s) ℂ)
    {p : Index} (hs : s ⊆ Patch.total p) : act s M p = Wave.onRegion hs M :=
  dite_eq_left hs

theorem eventually_total {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (l : Filter ℕ) (s : Finset Bit) : ∀ᶠ p in mesh l, s ⊆ Patch.total p :=
  ((Plane.selected_limit hν l).eventually (eventually_ge_atTop s)).mono
    fun p hp => hp.trans (Plane.selected_subset ν p)

/-- The second coordinate of the mesh tends to infinite volume even at a fixed
outer mesh index. -/
theorem volume_limit (l : Filter ℕ) :
    Tendsto (fun p : Index => p.2.1) (mesh l) atTop := by
  refine tendsto_atTop.mpr fun N => eventually_mesh.mpr <| Eventually.of_forall fun _ => ?_
  exact (eventually_ge_atTop N).mono fun _ h => Eventually.of_forall fun _ => h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
