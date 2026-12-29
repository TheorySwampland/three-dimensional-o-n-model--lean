module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense

/-! Products of local indicators test the magnetic subspace. The
physical embedding identifies each such product on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Magnetic

open MeasureTheory Loop.Time.Light Loop.Time.Light.Recover Filter Set
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

open Critical StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (Realization space project)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Footprint (completed patchGerm)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "mag" => Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he

variable {s : Set (Field 2)} {A M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}

private theorem indicator_zero (hs : MeasurableSet s)
    (hc : MeasurableSet[completed μ zeroRecord] s) :
    indicatorConstLp 2 hs (measure_ne_top μ.toMeasure _) (1:ℝ) ∈
      lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure := by
  let x := indicatorConstLp 2 hs (measure_ne_top μ.toMeasure _) (1:ℝ)
  have h : ⇑x =ᵐ[μ.toMeasure] mark s := indicatorConstLp_coeFn
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    (Recovery.Plane.Footprint.Approximation.read_completed
      ((Lp.memLp x).integrable one_le_two) zeroRecord_le ?_)
  exact ⟨_,(measurable_const.indicator hc).stronglyMeasurable,h⟩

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
  have hd := Recovery.Plane.Embedding.Local.distance r hν hS ha hl hn hu hv b y hY
  have hz := tendsto_nhds_unique hd (hb.limit.mono_left hu)
  rw [Loop.Time.Light.Plane.realize_origin,op,Reading.multiplier_state,magneticPoint,
    Recovery.Plane.Embedding.j_realize]
  exact dist_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)

set_option maxHeartbeats 800000 in
theorem indicator_mem (hs : MeasurableSet s) (hc : MeasurableSet[completed μ zeroRecord] s)
    (hb : Event ρ π g realize A M s) :
    indicatorConstLp 2 hs (measure_ne_top μ.toMeasure _) (1:ℝ) ∈ magneticSpace mag A M vac := by
  obtain ⟨_,b,_,h,hb,hc'⟩ := hb
  have hvv := event_vector r hν hS ha hl hn hu hv ht he hs hc h
  have hadj : IsSelfAdjoint (pullback realize (op V b)) := by
    change star (pullback realize (op V b)) = _
    rw [← pullback_star,show star (op V b) = _ from op_self V b]
  have hh := balanced_of_mem hb.mem hc' hadj vac
  rw [pullback_vector hvv] at hh
  exact hh

open Recovery.Plane.Local (rectangle)
open Recovery.Plane.Contact (pieces)

set_option maxHeartbeats 800000 in
theorem pieces_mem {D : Set ℂ} {δ : ℝ} {x : Lp ℝ 2 μ.toMeasure}
    (h : ∀ u v : ℂ, u.re ≤ v.re → u.im ≤ v.im → rectangle u v ⊆ D →
      Metric.diam (rectangle u v) < δ → ∀ s : Set (Field 2),
        MeasurableSet[patchGerm μ (rectangle u v)] s → Event ρ π g realize A M s)
    (hx : x ∈ closure (pieces r D δ)) : x ∈ magneticSpace mag A M vac := by
  refine pieces_span r hν hS ha hl hn (magneticSpace_closed _ _ _ _) ?_ hx
  intro I _ u v hre him hi hd G hG hme
  have hc : MeasurableSet[completed μ zeroRecord] (⋂ i, G i) := by
    let _ : MeasurableSpace (Field 2) := completed μ zeroRecord
    exact MeasurableSet.iInter fun i => Recovery.Plane.Footprint.patch_le_zeroRecord μ _ _ (hG i)
  exact indicator_mem r hν hS ha hl hn hu hv ht he hme hc
    (Event.finite (fun i => h _ _ (hre i) (him i) (hi i) (hd i) _ (hG i))
      (fun n => (r.mesh n).measurable) r.field.measurable)

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
