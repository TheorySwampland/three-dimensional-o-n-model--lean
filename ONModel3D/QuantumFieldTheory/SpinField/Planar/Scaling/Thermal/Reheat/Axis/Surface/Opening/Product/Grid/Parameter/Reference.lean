module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter.Seam

/-! The buffer reference inherits locality from the grid references
that approximate its action on the full vacuum. -/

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

open Recovery.Plane.Footprint.Exterior.Grid (Cell)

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
set_option maxHeartbeats 600000 in
theorem reference (hK : K.Nonempty) (ho : IsOpen E)
    (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0) (hm : Multiply.Magnetic.Cover locals E M)
    (hR : IsCompact R) (hDR : Disjoint (closure (g.D w)) R)
    (hY : Supported V t R Y) (hmethod : Multiply.Grid.Method realize t R) :
    Product.Magnetic.Active realize M β t Y (g.B w) (g.D w) := by
  classical
  have hBD : g.B w ⊆ g.D w := subset_closure.trans (g.nested w).2.2.2.1
  have hDE : closure (g.D w) ⊆ E := (g.nested w).2.2.2.2
  let hbig := Outer.sites_mono (g.D_window w) hBD t alignedPose
  have hcyc := commutant_dense hsep
  have hc : compacts E ≤ (compacts E).commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
  have hExtract := Product.Rows.screened r hS hβ ht he alignedPose_cell (g.B_window w) (g.D_window w)
    (g.D_open w) (g.nested w).2.2.2.1 (tracks g r hS hβ ht he hi hw hreg (.inl 0))
  have hDigits := exterior_digits g r hS hβ ht he hi hw hreg
  have hgrids : ∀ᶠ k in Multiply.Rows.depth, ∀ m n : ℕ, ∀ s : Finset Cell,
      Product.Magnetic.Active realize M β t Y (tiles (side m) (width n w) s) (g.D w) →
        ∃ hs : ∀ i, sites t alignedPose (tiles (side m) (width n w) s) i ⊆ sites t alignedPose (g.D w) i,
        Local realize M Y ((Product.Rows.referenceTable β hs k).read V) := by
    refine eventually_countable_forall.mpr fun m => eventually_countable_forall.mpr fun n =>
      eventually_countable_forall.mpr fun s => ?_
    by_cases hs : Product.Magnetic.Active realize M β t Y (tiles (side m) (width n w) s) (g.D w)
    · exact hs.mono fun _ hk _ => hk
    · exact .of_forall fun _ h => (hs h).elim
  filter_upwards [hExtract,hDigits,hgrids] with k hEk hDk hGk
  refine ⟨hbig,Product.Magnetic.reference_of (β := β) hu hv ht (g.D_window w) hDE hcyc hc hbig ?_⟩
  intro ε hε
  obtain ⟨u,hu_mem,hseam⟩ := seam_accuracy g r hS hβ hu hv ht he hi hw hreg hBD hDk hEk hε
  obtain ⟨m,hfit,hactive⟩ :=
    (grid_active g r hS hβ hu hv ht he hi hw hreg hK ho hsep hm hR hDR hY hmethod hu_mem.1).exists
  let s := (g.bufferCover u m).cells
  obtain ⟨n,hact,hsmall,hclose⟩ := (hactive.and (hseam m hfit)).exists
  obtain ⟨_,hlocal⟩ := hGk m n s hact
  exact ⟨Product.Rows.referenceTable β hsmall k,Product.Rows.reference_norm V β hsmall k,Product.Rows.reference_star hv β hsmall k,hlocal,hclose⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter
end
