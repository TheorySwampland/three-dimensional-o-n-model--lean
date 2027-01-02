module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Trial

/-! All the finitely many requested positions occur simultaneously in every sufficiently large actual experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart

open Finset Filter Critical
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical
open Shield.Cascade
open Shield.Cascade.Placement (mesh shell)
open Shield.Frontier.Letter.Physical
open Shield.Zoom (Cluster)
open Shield.Lattice (Regular point size)
open Experiment (Layout)
attribute [local instance 2000] indexDecidable stopDecidable
open Translation (Tilt)
open Recovery.Letter (Word)
open TreeLaw (charts)
open StatisticalMechanics (eventually_subset_box)

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}
variable [Fintype I] (C : Chart m n H t p d)
variable {L : Layout m} {A : Finset L.Index}

theorem occurs (i₀ : ℕ) {B : Type} [MeasurableSpace B] (T : ℕ → Tilt (Word B m))
    {S : ℕ → ℕ} (hS : Tendsto S atTop atTop) :
    ∀ᶠ j in atTop, C.Present i₀ (charts (T j) (S j) j) := by
  unfold Present
  refine eventually_all.mpr fun v => ?_
  obtain ⟨N,hN⟩ := (eventually_subset_box (shell (C.u v.1) (C.z v.1))).exists
  have he := hS.eventually (eventually_subset_box (box (Experiment.reach m (C.level i₀ v.1) N)))
  filter_upwards [eventually_ge_atTop (C.level i₀ v.1),he] with j hj hb
  exact Layout.mem_tiers.mpr ⟨hj,Layout.covered (hb.trans subset_union_right) (hN v.2.property)⟩

omit [Fintype I] in
theorem regular {B : Type} [MeasurableSpace B] (T : Tilt (Word B m)) (r N : ℕ) :
    Regular (charts T r N) := fun _ _ _ _ _ => rfl

theorem leaf_index (h : C.Present i₀ L) (hH : 100 ≤ H) (hw : Wide p) (ht : 100 ≤ t)
    (hL : Regular L) (hs : L.Separate) :
    (∀ x ∈ support h, ∃ z, x = Sum.inr z) ∧
    (support h : Set L.Index).Pairwise (fun i j => Disjoint (below L i) (below L j)) ∧
    Stationary.Interior (support h) (baseBox p d t (spacing m n i₀)) :=
  ⟨node_only h,apart h hH hw ht hL hs,interior h hH ht hL⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
