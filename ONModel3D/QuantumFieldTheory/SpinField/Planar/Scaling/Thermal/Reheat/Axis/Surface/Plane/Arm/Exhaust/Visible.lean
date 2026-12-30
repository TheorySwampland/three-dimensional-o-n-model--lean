module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Label
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Visible
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The individual rectangular germs accessible in an open window
generate a visible record. Each recovered function of that record has
a representative on the exact lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Metric Set
open Recovery.Cell (information_le information_eq)
open Equator.Contact.Outer.Multiply (rectangleRecord rectangle_margin)
open Recovery.Plane.Contact (compact_rectangle planePosition visible visible_of_events close_events
  event reached visible_reached)
open Recovery.Plane.Contact.Interior (approximate center_subset)
open Recovery.Plane.Footprint (ambient planeLift)
open Recovery.Plane.Hole.Seam (inner)
open Recovery.Plane.Local (rectangle)
open Recovery.Plane.Transport (pulled_le record embed)
open Recovery.Strong.Magnetic (info_le)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Boundary (germ germ_le)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped Topology

open Recovery.Plane.Contact (sampledInformation)
open Recovery.Plane.Transport (embedded)
open Recovery.Separation.Transfer (Square)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (R : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))

/-- All rectangles inside the window give visible completed germ events. -/
theorem rectangleRecord_visible (h : Opening.Expands R) {U : Set ℂ} (hU : IsOpen U) :
    rectangleRecord μ U ≤ visible R.field (fun n =>
      pulled_le (R.mesh n) (information_le (Equator.Plane.place '' (planePosition (a n) ⁻¹' U)))) := by
  let hD (n : ℕ) := pulled_le (R.mesh n)
    (information_le (Equator.Plane.place '' (planePosition (a n) ⁻¹' U)))
  refine iSup_le fun u => iSup_le fun v => iSup_le fun ⟨hre,him,hsub⟩ => ?_
  apply close_events
  let L := germ (planeLift '' rectangle u v)
  let _ : MeasurableSpace (Field 2) := ambient
  have hL : L ≤ ambient := (germ_le zero_lt_one).trans (info_le _)
  refine visible_of_events R.field hD hL fun s hs => ?_
  let x := event μ.toMeasure (hL s hs)
  have hx : x ∈ lpMeas ℝ ℝ L 2 μ.toMeasure := mem_lpMeas_indicatorConstLp hL hs _
  have hb : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1 := by
    filter_upwards [show ⇑x =ᵐ[μ.toMeasure] s.indicator (fun _ => (1 : ℝ))
      from indicatorConstLp_coeFn] with ω hω
    rw [hω]
    by_cases hω' : ω ∈ s <;> simp [hω']
  obtain ⟨d,hd,hmargin⟩ := rectangle_margin hU hre him hsub
  apply approximate (fun n => record ρ (hD n)) (embed R.field x)
  intro W hW
  obtain ⟨y,hy,ht⟩ := h u v hre him d hd x hx hb W hW
  refine ⟨y,fun n => lpMeas_mono ρ (MeasurableSpace.comap_mono ?_) (hy n),ht⟩
  simp only [information_eq]
  exact StatisticalMechanics.CenterPlane.observed_mono (center_subset (a n) hmargin)

/-- The full rectangle record admits strong representatives in the exact planar observation. -/
theorem rectangleRecord_reached (h : Opening.Expands R) {U : Set ℂ} (hU : IsOpen U) :
    lpMeas ℝ ℝ (rectangleRecord μ U) 2 μ.toMeasure ≤ reached R.field (fun n =>
      pulled_le (R.mesh n) (information_le (Equator.Plane.place '' (planePosition (a n) ⁻¹' U)))) :=
  (lpMeas_mono _ (rectangleRecord_visible R h hU)).trans (visible_reached _ _)

variable {U : Set ℂ}

/-- Lift a real observable to exact planar records on the original lattice. -/
theorem rectangleRecord_square (h : Opening.Expands R) (hU : IsOpen U) {f : Field 2 → ℝ}
    (hf : Measurable[rectangleRecord μ U] f) (hLp : MemLp f 2 μ.toMeasure) :
    ∃ p : ℕ → SpinConfiguration 2 → ℝ, (∀ n, Measurable[sampledInformation (a n) U] (p n)) ∧
      Square ρ (fun n => p n ∘ π n) (f ∘ G) := by
  let x := hLp.toLp f
  have hx : x ∈ lpMeas ℝ ℝ (rectangleRecord μ U) 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hf.stronglyMeasurable.aestronglyMeasurable.congr hLp.coeFn_toLp.symm)
  obtain ⟨y,hy,ht⟩ := rectangleRecord_reached R h hU hx
  have hrep (n : ℕ) : ∃ q : SpinConfiguration 2 → ℝ,
      Measurable[sampledInformation (a n) U] q ∧ ⇑(y n) =ᵐ[ρ] q ∘ π n := by
    have hn : y n ∈ lpMeas ℝ ℝ ((sampledInformation (a n) U).comap (π n)) 2 ρ := hy n
    obtain ⟨w,hw,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hn
    let _ : MeasurableSpace (SpinConfiguration 2) := sampledInformation (a n) U
    obtain ⟨q,hq,hwq⟩ := hw.measurable.exists_eq_measurable_comp
    rw [hwq] at he
    exact ⟨q,hq,he⟩
  choose p hp he using hrep
  exact ⟨p,hp,(Recovery.Plane.Transport.tendsto_iff he (embedded R.field hLp.coeFn_toLp)).mp ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust
end
