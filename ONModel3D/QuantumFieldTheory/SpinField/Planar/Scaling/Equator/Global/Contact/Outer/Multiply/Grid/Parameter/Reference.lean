module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Seam

/-! The buffer reference inherits locality from the grid references
that approximate its action on the full vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Critical Filter MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Recovery.Plane (Realization)
open Recovery.Plane.Contact (exceptional)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint.Exterior.Grid (Cell)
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
set_option maxHeartbeats 600000 in
theorem Collar.reference (hK : K.Nonempty) (ho : IsOpen E)
    (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0) (hm : Magnetic.Cover locals E M)
    (hR : IsCompact R) (hDR : Disjoint (closure (g.D w)) R)
    (hY : Supported V t R Y) (hmethod : Grid.Method realize t R) :
    Active realize M ν t Y (g.B w) (g.D w) := by
  classical
  have hBD : g.B w ⊆ g.D w := subset_closure.trans (g.nested w).2.2.2.1
  have hDE : closure (g.D w) ⊆ E := (g.nested w).2.2.2.2
  let hbig := Outer.sites_mono (g.D_window w) hBD t alignedPose
  have hcyc := commutant_dense hsep
  have hc : compacts E ≤ (compacts E).commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
  have hExtract := Rows.screened r hν hS ha hl hn ht he alignedPose_cell (g.B_window w) (g.D_window w)
    (g.D_open w) (g.nested w).2.2.2.1 (g.tracks r hν hS ha hl hn ht he hi hw hreg (.inl 0))
  have hDigits := g.exterior_digits r hν hS ha hl hn ht he hi hw hreg
  have hgrids : ∀ᶠ k in Rows.depth, ∀ m n : ℕ, ∀ s : Finset Cell,
      Active realize M ν t Y (tiles (side m) (width n w) s) (g.D w) →
        ∃ hs : ∀ i, sites t alignedPose (tiles (side m) (width n w) s) i ⊆ sites t alignedPose (g.D w) i,
        Local realize M Y ((Rows.referenceTable ν hs k).read V) := by
    refine eventually_countable_forall.mpr fun m => eventually_countable_forall.mpr fun n =>
      eventually_countable_forall.mpr fun s => ?_
    by_cases hs : Active realize M ν t Y (tiles (side m) (width n w) s) (g.D w)
    · exact hs.mono fun _ hk _ => hk
    · exact .of_forall fun _ h => (hs h).elim
  filter_upwards [hExtract,hDigits,hgrids] with k hEk hDk hGk
  refine ⟨hbig,Magnetic.reference_of hν hu hv ht (g.D_window w) hDE hcyc hc hbig ?_⟩
  intro ε hε
  obtain ⟨u,hu_mem,hseam⟩ := g.seam_accuracy r hν hS ha hl hn hu hv ht he hi hw hreg hBD hDk hEk hε
  obtain ⟨m,hfit,hactive⟩ :=
    (g.grid_active r hν hS ha hl hn hu hv ht he hi hw hreg hK ho hsep hm hR hDR hY hmethod hu_mem.1).exists
  let s := (g.bufferCover u m).cells
  obtain ⟨n,hact,hsmall,hclose⟩ := (hactive.and (hseam m hfit)).exists
  obtain ⟨_,hlocal⟩ := hGk m n s hact
  exact ⟨Rows.referenceTable ν hsmall k,reference_norm V ν hsmall k,reference_star hv ν hsmall k,hlocal,hclose⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
