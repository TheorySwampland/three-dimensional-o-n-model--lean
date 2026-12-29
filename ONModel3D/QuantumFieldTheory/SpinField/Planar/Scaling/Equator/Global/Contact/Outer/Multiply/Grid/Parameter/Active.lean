module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Accuracy.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Subdivision

/-! The grid selected from the smaller closed buffer admits the local
magnetic subdivision on every sufficiently fine side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Critical Filter MeasureTheory Metric Set StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Loop.Time.Light
open Loop.Time.Light.Plane (localNet_mono)
open NonGaussian (betaChi)
open Recovery.Plane (Realization)
open Recovery.Plane.Contact (exceptional)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint.Exterior.Grid (inset inset_anti)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {K E : Set ℂ} (g : Collar K E)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "compacts" => Loop.Time.Light.Plane.compactNet hν hv (ht.mono_left hu)
local notation "locals" => Loop.Time.Light.Plane.localNet hν hv (ht.mono_left hu)

variable {M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer} {R : Set ℂ}

include r hν hS ha hl hn hu hv ht he hi hw hreg in
/-- The exterior gap selects the buffer cover, and the compact local
cover controls every individual shrunken cell in its subdivision. -/
theorem Collar.grid_active (hK : K.Nonempty) (ho : IsOpen E)
    (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0) (hm : Magnetic.Cover locals E M)
    (hR : IsCompact R) (hDR : Disjoint (closure (g.D w)) R)
    (hY : Supported V t R Y) (hmethod : Grid.Method realize t R)
    {u : ℝ} (hwu : w < u) :
    ∀ᶠ m : ℕ in atTop, let s := (g.bufferCover u m).cells
      tiles (side m) 0 s ⊆ g.B w ∧
      ∀ᶠ n : ℕ in atTop, Active realize M ν t Y (tiles (side m) (width n w) s) (g.D w) := by
  have hKB : K ⊆ g.B u := calc
    K ⊆ interior (g.A u) := (g.nested u).1
    _ ⊆ closure (g.A u) := interior_subset.trans subset_closure
    _ ⊆ g.C u := (g.nested u).2.1
    _ ⊆ closure (g.C u) := subset_closure
    _ ⊆ interior (g.B u) := (g.nested u).2.2.1
    _ ⊆ g.B u := interior_subset
  have hBD : g.B w ⊆ g.D w := subset_closure.trans (g.nested w).2.2.2.1
  have hDE : closure (g.D w) ⊆ E := (g.nested w).2.2.2.2
  have hB : IsCompact (g.B w) :=
    isCompact_iff_isClosed_bounded.mpr ⟨g.B_closed w,(g.B_window w).bounded⟩
  obtain ⟨η,hη,_,_,_,hbuffer⟩ := g.buffer hw hwu
  have hin : g.B u ⊆ interior (g.B w) :=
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
    exact (localNet_mono hν hv (ht.mono_left hu) hsubset).trans (hball x ((hcell p hp).1 hx))
  have hsub : tiles (side m) (padding n w) s ⊆ g.D w :=
    (tiles_subset_zero m (padding_pos n w).le s).trans hfitD
  refine Magnetic.subdivision r hν hS ha hl hn hu hv ht he hi
    (g.D_window w) ho hDE hsep hm hR hDR hY hmethod (side_pos m)
    (padding_pos n w) (padding_lt_width n w) hcard hsub hsmall ?_ ?_ ?_
  · intro q
    exact g.tracks r hν hS ha hl hn ht he hi hw hreg (.inr (m,n,q,0))
  · intro q
    exact g.tracks r hν hS ha hl hn ht he hi hw hreg (.inr (m,n,q,1))
  · exact g.tracks r hν hS ha hl hn ht he hi hw hreg (.inr (m,n,s,2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
