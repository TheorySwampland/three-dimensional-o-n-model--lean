module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Upgrade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Patch

/-! The commutant supplies the common cyclic tests as soon as the
vacuum separates the algebra of a bounded enlargement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Loop.Time.Light.Recover
open Equator.Contact.Outer.Multiply.Magnetic
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)

local notation "compacts" => Surface.Plane.compactNet β hv (ht.mono_left hu)
local notation "locals" => Surface.Plane.localNet β hv (ht.mono_left hu)

variable {D E : Set ℂ}
    {A M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}

open Multiply.Rows (Sites patch low depth)
open Product.Rows (referenceTable)
open Entry.Reveal (seen)

def Coefficients (ρ : Measure Ξ) (μ : FieldLaw 2) (β : ℕ → Band)
    (π : ℕ → Ξ → Config) (g : Ξ → Field 2) (V : Ultrafilter Index)
    {Q B : Sites} (P : Sites) (hq : ∀ i, Q i ⊆ B i) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {L : Field 2 → I},
    (∀ j, MeasurableSet (L ⁻¹' {j})) → ∀ u : ℝ, 0 < u → ∀ᶠ k in depth,
    ∀ b : ∀ i, Entry.Head (B i) (P i) (k i) → I,
      Multiply.Rows.Strong (A := B) (P := P) (k := k) ρ π g L b →
      ∀ {d : ℕ → ℕ} (hd : d ≤ k) (T : Multiply.Rows.Table (low Q d)) (i j : I),
        ComplexScalar ρ μ π g V (fun p σ =>
          Product.Rows.rimCoefficient β k b (Multiply.Rows.raise hq hd T) i j u p
            (Entry.rim (B p.1) (P p.1) (k p.1) σ))

variable {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    {Q : Sites} {B : Set ℂ}

include hS hR he in
set_option maxHeartbeats 1500000 in
theorem local_of_coefficients (hi : Expands r) (hB : Sweep.Window B)
    (hD : Sweep.Window D) (hd : IsOpen D) (hBD : closure B ⊆ D)
    (ho : IsOpen E) (hDE : closure D ⊆ E)
    (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0) (hm : Cover locals E M)
    (hD' : ∃ J, Opening.Transports ρ β μ π g
      (fun i => seen ↑(sites t alignedPose D i)) J)
    (hq : ∀ i, Q i ⊆ sites t alignedPose B i)
    (hy : ∀ Z ∈ region V (patch (sites t alignedPose D)) (Multiply.Rows.patch_fit hv _), Commute Z Y)
    (hRef : ∀ᶠ k in depth, Local realize M Y
      ((referenceTable β (sites_mono hD (subset_closure.trans hBD) t alignedPose) k).read V))
    (hCoeff : Coefficients ρ μ β π g V (sites t alignedPose D) hq)
    {Z : Ultra.operators Wave.Layer} (hz : Wave.On V (patch Q) Z) :
    Local realize M Y (Ultra.operator V Z) := by
  have hcyc := commutant_dense hsep
  have hc : compacts E ≤ (compacts E).commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
  have hsites := sites_mono hD (subset_closure.trans hBD) t alignedPose
  obtain ⟨J,hJ⟩ := hD'
  let _ := instMeasurableSpaceField 2
  have hprep := Product.Rows.prepared r hS hR ht he alignedPose_cell hB hD hd hBD hJ
  refine Product.Rows.of_prepared hu hv (Surface.Plane.realize_origin β hv (ht.mono_left hu))
    hcyc (commutant_on (β := β) hu hv ht hc hD hDE) hy hq hsites hprep hRef ?_ ?_ hz
  · intro I _ _ L hL
    exact Eventually.of_forall fun k b hs =>
      mask r hS hR hu hv ht he hi hD ho hDE hcyc hc hm hsites hL k b hs
  · intro I _ _ L hL u hr
    filter_upwards [hCoeff hL u hr] with k hk
    intro b hs d hd T i j
    exact factor r hS hR hu hv ht he hi hD ho hDE hcyc hc hm hsites hL k b hs
      hr (Multiply.Rows.raise hq hd T) i j (hk b hs hd T i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
