module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Represented
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Forecast.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Slit.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Eventual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero
import Mathlib.Tactic.FinCases

/-! Recover the magnetic record of a closed rectangle on every
slightly larger thermal lattice rectangle. The strip hypothesis
is used only for the three products of buffered resets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Loop.Time.Light.Plane (nested nested_le)
open Recovery.Plane (space)
open Recovery.Plane.Hole
open Recovery.Plane.Hole.Rectangle (coord hole collar)
open Recovery.Plane.Hole.Seam (place_of_not_mem lattice)
open Recovery.Plane.Footprint (germ_le_zeroRecord planeLift le_completed)
open Recovery.Plane.Local (rectangle)
open Recovery.Separation.Transfer (Square)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Surface.Plane (Hilbert)
open Surface.Plane.Arm (ReadingLaw)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

include r hS h he

theorem reading_law :
    ∃ I : space μ →ₗᵢ[ℂ] Hilbert b (nested_le U hW) (ht.mono_left hu),
      ReadingLaw ρ b μ π G (nested_le U hW) (ht.mono_left hu) I := by
  obtain ⟨η,hη,c,hc,L,hL,hg⟩ := Length.Remote.growth Planar.Current.bounded_twist
  have hQ : μ ∈ Reheat.family S := ⟨b,a,z,h⟩
  have hline := Reheat.Axis.strict (h.strict hS hg hη hc hL)
  obtain ⟨M,D,hM⟩ := Reheat.family_reconstructs hS hQ
  obtain ⟨Y⟩ := Reheat.Axis.traces hS hg hη hc hL hQ hline hM.1
  have hfit := Surface.Slab.available r hS h hg hη hc hL he Y
  obtain ⟨f,hf⟩ := Surface.Plane.choose_readings Y hfit
  exact Surface.Plane.Arm.exists_reading_law r hS h hu (nested_le U hW) ht he Y hf

local notation "R" => (fun n => (Subtype.val (a n))⁻¹)

set_option maxHeartbeats 1500000 in
private theorem recover {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im)
    (δ : ℝ) (hδ : 0 < δ) (x : Lp ℝ 2 μ.toMeasure)
    (hx : x ∈ lpMeas ℝ ℝ (Recovery.Separation.Boundary.germ (planeLift '' rectangle u v))
      2 μ.toMeasure) (hb : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1)
    (hs : Surface.Strip.StripTest b hW (ht.mono_left hu)) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ Reduce.view (r.mesh i) (Reduce.center (a i) u v δ)) ∧
      Tendsto y U (𝓝 (Recovery.Plane.Transport.embed r.field x)) := by
  have htw := Planar.Current.bounded_twist
  have hc := Guard.corner htw
  have hr := (Reduce.inverse_tendsto h.fine).mono_left hu
  have ho (i : Fin 2) : coord u i ≤ coord v i := by
    fin_cases i
    · exact hre
    · exact him
  have hx₀ : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    lpMeas_mono _ (germ_le_zeroRecord _) hx
  obtain ⟨d,hd⟩ := reading r hS h x hx₀ hb
  obtain ⟨A,hA⟩ := Narrow.exists_strip r hS h (K := rectangle u v) x
    ((mem_lpMeas_iff_aestronglyMeasurable.mp hx).mono
      (le_completed ((germ_le_zeroRecord _).trans zeroRecord_le))) hb
  obtain ⟨I,l⟩ := reading_law r hS h hu hW ht he
  refine Removal.far r hS h hre him hx hb hu hc ?_
  filter_upwards [Reduce.eventually_frame u v δ] with M hM
  obtain ⟨hm,hbot,htop,hframe⟩ := hM
  refine Removal.seams r hS h hre him hx hb hu hc hδ (Guard.thin htw) hm hbot htop ?_
  filter_upwards [Reduce.eventually_width hδ] with w hw
  obtain ⟨hw₀,hwδ,hw₁⟩ := hw
  let Y := hole R u v δ M w
  let Z := collar R u v δ M w
  have hsep := Rectangle.eventually_separated (M := M) hr ho hδ hw₀
  have hroom := Rectangle.eventually_room hr ho hδ.le hw₀.le hframe
  have hprice := Buffer.priced b (Surface.Sheet.block htw) Y Z (nested_le U hW)
    (div_pos hw₀ (by norm_num : (0:ℝ) < 3)) hr hsep hroom
  have htr := Buffer.truncates (Buffer.screens (Guard.slit_of_twist htw))
    hr (h.mass.mono_left hu) Y Z hroom
  refine Buffer.localization r hu (nested_le U hW) x d (Layer.holes Y Finset.univ)
    (Recovery.Plane.Hole.Seam.lattice a u v δ M w) (place_of_not_mem a hw₀.le hwδ hw₁) hd htr ?_
  refine Buffer.predict b Y Z (nested_le U hW) hsep hprice d ?_
  exact Narrow.variance r hS h hu hW (ht.mono_left hu) l A d x hx₀ hb hA hd
    (Narrow.joint_commute (M := M) r hS h hu hW ht he A x hA ho hδ hw₀ hs)

theorem expands_of_strip
    (hs : ∀ (U' : Ultrafilter ℕ) (hu' : (U' : Filter ℕ) ≤ atTop),
      Surface.Strip.StripTest b hW (ht.mono_left hu')) :
    Expands r := by
  intro u v hre him δ hδ x hx hb U' hu'
  exact recover r hS h hu' hW ht he hre him δ hδ x hx hb (hs U' hu')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
