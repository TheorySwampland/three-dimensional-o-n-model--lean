module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Accuracy.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Subdivision

/-! The grid selected from the smaller closed buffer admits the local
magnetic subdivision on every sufficiently fine side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Grid Equator.Contact.Outer.Multiply.Grid.Parameter
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Recovery.Plane.Contact (exceptional)
open Recovery.Strong.Mesh (field)
open scoped Topology

open Metric
open Recovery.Plane.Footprint.Exterior.Grid (inset inset_anti)

variable {K E : Set ℂ} (g : Collar K E)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)
local notation "compacts" => Surface.Plane.compactNet β hv (ht.mono_left hu)
local notation "locals" => Surface.Plane.localNet β hv (ht.mono_left hu)

variable {M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer} {R : Set ℂ}

include r hS hβ hu hv ht he hi hw hreg in
/-- The exterior gap selects the buffer cover, and the compact local
cover controls every individual shrunken cell in its subdivision. -/
theorem grid_active (hK : K.Nonempty) (ho : IsOpen E)
    (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0) (hm : Multiply.Magnetic.Cover locals E M)
    (hR : IsCompact R) (hDR : Disjoint (closure (g.D w)) R)
    (hY : Supported V t R Y) (hmethod : Multiply.Grid.Method realize t R)
    {u : ℝ} (hwu : w < u) :
    ∀ᶠ m : ℕ in atTop, let s := (g.bufferCover u m).cells
      tiles (side m) 0 s ⊆ g.B w ∧
      ∀ᶠ n : ℕ in atTop, Product.Magnetic.Active realize M β t Y (tiles (side m) (width n w) s) (g.D w) := by
  have hKB : K ⊆ g.B u := calc
    K ⊆ _root_.interior (g.A u) := (g.nested u).1
    _ ⊆ closure (g.A u) := interior_subset.trans subset_closure
    _ ⊆ g.C u := (g.nested u).2.1
    _ ⊆ closure (g.C u) := subset_closure
    _ ⊆ _root_.interior (g.B u) := (g.nested u).2.2.1
    _ ⊆ g.B u := interior_subset
  have hBD : g.B w ⊆ g.D w := subset_closure.trans (g.nested w).2.2.2.1
  have hDE : closure (g.D w) ⊆ E := (g.nested w).2.2.2.2
  have hB : IsCompact (g.B w) :=
    isCompact_iff_isClosed_bounded.mpr ⟨g.B_closed w,(g.B_window w).bounded⟩
  obtain ⟨η,hη,_,_,_,hbuffer⟩ := g.buffer hw hwu
  have hin : g.B u ⊆ _root_.interior (g.B w) :=
    (self_subset_thickening hη _).trans (interior_maximal hbuffer isOpen_thickening)
  obtain ⟨d,hd,hball⟩ := hm _ hB (hBD.trans (subset_closure.trans hDE))
  filter_upwards [choose_grid (g.B_closed u) (g.B_window u).bounded hin (hK.mono hKB) hBD hd]
    with m hgrid
  let s := (g.bufferCover u m).cells
  obtain ⟨hcell,hfit,hfitD,hcard,_⟩ := hgrid
  refine ⟨hfit,.of_forall fun n => ?_⟩
  have hsmall (p) (hp : p ∈ s) : locals (inset (side m) p (padding n w)) ≤ M := by
    obtain ⟨x,hx,_⟩ := ((g.bufferCover u m).selected p).mp hp
    have hsubset : inset (side m) p (padding n w) ⊆ Metric.ball x d :=
      fun y hy => (hcell p hp).2 y (inset_anti _ _ (padding_pos n w).le hy) x hx
    exact (Surface.Plane.localNet_mono β hv (ht.mono_left hu) hsubset).trans (hball x ((hcell p hp).1 hx))
  have hsub : tiles (side m) (padding n w) s ⊆ g.D w :=
    (tiles_subset_zero m (padding_pos n w).le s).trans hfitD
  refine Product.Magnetic.subdivision r hS hβ hu hv ht he hi
    (g.D_window w) ho hDE hsep hm hR hDR hY hmethod (side_pos m)
    (padding_pos n w) (padding_lt_width n w) hcard hsub hsmall ?_ ?_ ?_
  · intro q
    exact tracks g r hS hβ ht he hi hw hreg (.inr (m,n,q,0))
  · intro q
    exact tracks g r hS hβ ht he hi hw hreg (.inr (m,n,q,1))
  · exact tracks g r hS hβ ht he hi hw hreg (.inr (m,n,s,2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter
end
