module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Vector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Vector

/-! Use an isometric copy of the plane record for the chosen mesh
filter. Finite products of local indicators generate all magnetic
vectors from small separated rectangles. -/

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
open Recovery.Plane (space project)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Footprint (completed patchGerm)
open Recovery.Plane.Local (rectangle)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)
open Surface.Plane (Hilbert)
open Surface.Plane.Arm (ReadingLaw)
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

include r hS hR he in
theorem reading_law :
    ∃ I : space μ →ₗᵢ[ℂ] Hilbert β hv (ht.mono_left hu),
      ReadingLaw ρ β μ π g hv (ht.mono_left hu) I := by
  obtain ⟨η,hη,c,hc,L,hL,hg⟩ := Length.Remote.growth Planar.Current.bounded_twist
  have hQ : μ ∈ Reheat.family S := ⟨β,a,z,hR⟩
  have hline := Reheat.Axis.strict (hR.strict hS hg hη hc hL)
  obtain ⟨M,D,hM⟩ := Reheat.family_reconstructs hS hQ
  obtain ⟨Y⟩ := Reheat.Axis.traces hS hg hη hc hL hQ hline hM.1
  have hfit := Surface.Slab.available r hS hR hg hη hc hL he Y
  obtain ⟨f,hf⟩ := Surface.Plane.choose_readings Y hfit
  exact Surface.Plane.Arm.exists_reading_law r hS hR hu hv ht he Y hf

def j : space μ →ₗᵢ[ℂ] Hilbert β hv (ht.mono_left hu) :=
  (reading_law r hS hR hu hv ht he).choose

theorem j_law : ReadingLaw ρ β μ π g hv (ht.mono_left hu) (j r hS hR hu hv ht he) :=
  (reading_law r hS hR hu hv ht he).choose_spec

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)
local notation "mag" => Product.Magnetic.j r hS hR hu hv ht he

variable {s : Set (Field 2)} {A M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}

set_option maxHeartbeats 600000 in
theorem event_vector (hs : MeasurableSet s) (hc : MeasurableSet[completed μ zeroRecord] s)
    {b : ℕ → Reading} (hb : Square ρ (fun i x => (b i).value (π i x)) (mark s ∘ g)) :
    op V b (realize vac) = realize (magneticPoint mag
      (indicatorConstLp 2 hs (measure_ne_top μ.toMeasure _) (1:ℝ))) := by
  let x := indicatorConstLp 2 hs (measure_ne_top μ.toMeasure _) (1:ℝ)
  let y := project μ (complexVector x)
  have h : ⇑x =ᵐ[μ.toMeasure] mark s := indicatorConstLp_coeFn
  have hy : y.val = complexVector x :=
    Submodule.starProjection_eq_self_iff.mpr (complexVector_mem (indicator_zero hs hc))
  have hY : ⇑y.val =ᵐ[μ.toMeasure] fun φ => (mark s φ : ℂ) := by
    rw [hy]
    exact (Complex.ofRealCLM.coeFn_compLp' x).trans (h.fun_comp Complex.ofRealCLM)
  rw [Surface.Plane.realize_origin]
  exact (j_law r hS hR hu hv ht he).represented_along b y hY (hb.limit.mono_left hu)

set_option maxHeartbeats 800000 in
theorem indicator_mem (hs : MeasurableSet s) (hc : MeasurableSet[completed μ zeroRecord] s)
    (hb : Event ρ π g realize A M s) :
    indicatorConstLp 2 hs (measure_ne_top μ.toMeasure _) (1:ℝ) ∈ magneticSpace mag A M vac := by
  obtain ⟨_,b,_,h,hb,hc'⟩ := hb
  have hvv := event_vector r hS hR hu hv ht he hs hc h
  have hadj : IsSelfAdjoint (pullback realize (op V b)) := by
    change star (pullback realize (op V b)) = _
    rw [← pullback_star,show star (op V b) = _ from op_self V b]
  have hh := balanced_of_mem hb.mem hc' hadj vac
  rw [pullback_vector hvv] at hh
  exact hh

set_option maxHeartbeats 800000 in
theorem pieces_mem {D : Set ℂ} {δ : ℝ} {x : Lp ℝ 2 μ.toMeasure}
    (h : ∀ u v : ℂ, u.re ≤ v.re → u.im ≤ v.im → rectangle u v ⊆ D →
      Metric.diam (rectangle u v) < δ → ∀ s : Set (Field 2),
        MeasurableSet[patchGerm μ (rectangle u v)] s → Event ρ π g realize A M s)
    (hx : x ∈ closure (pieces r D δ)) : x ∈ magneticSpace mag A M vac := by
  refine pieces_span r hS hR (magneticSpace_closed _ _ _ _) ?_ hx
  intro I _ u v hre him hi hd G hG hme
  have hc : MeasurableSet[completed μ zeroRecord] (⋂ i, G i) := by
    let _ : MeasurableSpace (Field 2) := completed μ zeroRecord
    exact MeasurableSet.iInter fun i => Recovery.Plane.Footprint.patch_le_zeroRecord μ _ _ (hG i)
  exact indicator_mem r hS hR hu hv ht he hme hc
    (Event.finite (fun i => h _ _ (hre i) (him i) (hi i) (hd i) _ (hG i))
      (fun n => (r.mesh n).measurable) r.field.measurable)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
