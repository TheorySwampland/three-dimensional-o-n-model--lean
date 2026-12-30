module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Heat.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Heat
import Mathlib.Tactic.Positivity

/-! At positive time, compressing the shifted table to a finite field
record gives an arbitrarily accurate prediction. Its row limits lie
in the closed image of the magnetic isometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Heat

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Loop.Time Equator.Loop.Time.Light
open Planar.Recovery.Plane (space face face_le)
open Planar.Recovery.Plane.Hole (Reading)
open Planar.Recovery.Plane.Transport (record pulled_le)
open Planar.Recovery.Plane.Embedding (subspace realVector)
open Planar.Recovery.Plane.Arm.Heat (predict movedValue)
open Recovery.Strong.Mesh (field)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector)
open Ultra
open Light.Plane (nested nested_le)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => realize β v₀ τ

variable {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)

open Planar.Recovery (location)
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Arm.Heat (planeSet plane_near moved_measurable moved_bound heated_window
  unit_mem unit_norm coefficient coefficient_bound complexVector_norm signed_error predict_dist_sq)
open Recovery.Cell (Row read information information_eq)
open Opening.Block.Distance (local_record)

private theorem face_record : information planeSet = face := information_eq _

variable (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

set_option maxHeartbeats 1200000 in
include r hS hβ l he in
theorem of_readings (b : ℕ → Reading) {D : Set ℂ} (hD : Bornology.IsBounded D)
    (hfit : ∀ᶠ i in U, ∀ j ∈ (b i).s, planePosition (a i) j.1 ∈ D)
    {s : ℝ} (hs : 0 < s) :
    (clock β t).evolution V ((s:ℂ)*Complex.I) (Equator.Contact.Outer.Multiply.Magnetic.op V b (vector V (state β))) ∈
      Set.range ((P).comp J) := by
  let m := Light.Plane.count t s
  let X (i : ℕ) := movedValue (b i) (2*m i)
  have hXm (i : ℕ) : Measurable (X i) := moved_measurable _ _
  have hXb (i : ℕ) (σ : SpinConfiguration 2) : |X i σ| ≤ 1 := moved_bound _ _ _
  have hX (i : ℕ) : MemLp (X i) 2 (XY.freeState (β i)).toMeasure := unit_mem (hXm i) (hXb i)
  obtain ⟨E,hE,hsep,hloc⟩ := heated_window hs (Embedding.duration ht he hs) hD hu b hfit
  let A (i : ℕ) := location (a i) ⁻¹' E
  have hA : Recovery.Block.Unit.Moving E a A := hE.moving hβ.fine
  obtain ⟨c,hc⟩ := Recovery.Block.generates E μ
  have hOne := prediction hS hβ hA hc (plane_near a) hsep
  let f := act (wholePower β m) (row β b)
  rw [row_vector v₀,clock_embed β v₀ τ hs,operator_vector]
  change embed β v₀ (vector U f) ∈ Set.range ((P).comp J)
  rw [← ((P).comp J).isometry.isClosedEmbedding.isClosed_range.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let d := (ε^2/32)^2
  have hd : 0 < d := by positivity
  obtain ⟨j,hj,hjm⟩ := ((hOne d hd).and (local_record hS z hc hA.contains)).exists
  let C (i : ℕ) := coefficient (XY.freeState (β i)) c j (field S (fun _ => z i) (a i)) (X i)
  have hC (i : ℕ) (k : Row j) : |C i k| ≤ 1 := coefficient_bound (hXb i) k
  let Z (i : ℕ) := C i ∘ read c j ∘ field S (fun _ => z i) (a i)
  have hZ (i : ℕ) : MemLp (Z i) 2 (XY.freeState (β i)).toMeasure :=
    unit_mem ((measurable_of_finite (C i)).comp
      ((Recovery.Cell.measurable_read c j).comp (r.measurable i))) (fun _ => hC i _)
  let u (i : ℕ) := (hZ i).toLp (Z i)
  have hUb (i : ℕ) : ‖complexVector (u i)‖ ≤ 1 := by
    change ‖complexVector ((hZ i).toLp (Z i))‖ ≤ 1
    rw [complexVector_norm]
    exact unit_norm (hZ i) (fun _ => hC i _)
  let g := predicted β u hUb
  obtain ⟨w,hw⟩ := Heat.row_limit r hu hc j C hC (fun i => (hZ i).coeFn_toLp)
  have hg : embed β v₀ (vector U g) ∈ Set.range ((P).comp J) := by
    refine prediction_vector r hS hβ hu hW ht l u hUb ?_ hw
    intro i
    filter_upwards [(hZ i).coeFn_toLp] with σ hσ
    rw [show u i σ = Z i σ from hσ]
    exact hC i _
  have hdist : ∀ᶠ i in U, ‖(f-g).val i‖ ≤ ε/2 := by
    filter_upwards [hj.filter_mono hu,hjm.filter_mono hu,hloc] with i hji hjmi hli
    have hXi : Measurable[information (A i)] (X i) :=
      Recovery.Cell.measurable_local (hXm i) hli
    have he' := signed_error (r.measurable i) hjmi hji hXi (hXb i)
    change (∫ σ, (((XY.freeState (β i)).toMeasure[X i | information planeSet]) σ -
        ((XY.freeState (β i)).toMeasure[Z i | information planeSet]) σ)^2 ∂(XY.freeState (β i)).toMeasure) ≤ 8*Real.sqrt d at he'
    rw [face_record,← predict_dist_sq (XY.freeState (β i)) (hX i) (hZ i),predict_moved (β i) (b i) (m i) (hX i)] at he'
    change ‖(f-g).val i‖^2 ≤ 8 * Real.sqrt d at he'
    rw [show Real.sqrt d = ε^2/32 from Real.sqrt_sq (by positivity)] at he'
    have hε' : ‖(f-g).val i‖^2 ≤ (ε/2)^2 := by linarith
    simpa only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (half_pos hε).le] using sq_le_sq.mp hε'
  refine ⟨embed β v₀ (vector U g),hg,?_⟩
  rw [(embed β v₀).dist_map,dist_eq_norm,← map_sub]
  exact (le_of_tendsto (norm_vector U (f-g)) hdist).trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Heat
end
