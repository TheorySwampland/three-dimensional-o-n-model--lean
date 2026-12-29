module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Code.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Recover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Countable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh

/-! Binary codes for the common record of two windows and for the two
records that omit one window only, and readings of their functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Recovery.Block.Refresh (clip clip_bound clip_eq measurable_clip)
open Recovery.Plane.Footprint (J J_le J_mono)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Product (Code Chart)
open Hole (Reading)
open NonGaussian (betaChi)
open scoped Topology

/-- The window omitted by a slot. The first slot reads outside the second
window and the second slot reads outside the first. -/
def omitted (X Y : Set ℂ) : Fin 2 → Set ℂ := ![Y,X]

structure Codes (μ : FieldLaw 2) (X Y : Set ℂ) where
  c : Field 2 → Code
  x : Fin 2 → Field 2 → Code
  measurable_c : Measurable[J μ (closure (X ∪ Y))ᶜ] c
  measurable_x : ∀ i, Measurable[J μ (closure (omitted X Y i))ᶜ] (x i)
  generates_c : Record.Generates μ.toMeasure (J μ (closure (X ∪ Y))ᶜ) c
  generates_x : ∀ i, Record.Generates μ.toMeasure (J μ (closure (omitted X Y i))ᶜ) (x i)

theorem exists_codes (μ : FieldLaw 2) (X Y : Set ℂ) : Nonempty (Codes μ X Y) := by
  have : MeasurableSpace.CountablyGenerated (Field 2) := Contact.countable_field
  obtain ⟨c,hc,hc'⟩ := Record.exists_generator μ.toMeasure (J_le μ (closure (X ∪ Y))ᶜ)
  choose x hx hx' using fun i : Fin 2 =>
    Record.exists_generator μ.toMeasure (J_le μ (closure (omitted X Y i))ᶜ)
  exact ⟨⟨c,x,hc,hx,hc',hx'⟩⟩

variable {μ : FieldLaw 2} {X Y : Set ℂ}

theorem omitted_subset (X Y : Set ℂ) (i : Fin 2) : omitted X Y i ⊆ X ∪ Y := by
  fin_cases i
  · exact Set.subset_union_right
  · exact Set.subset_union_left

theorem common_le (μ : FieldLaw 2) (X Y : Set ℂ) (i : Fin 2) :
    J μ (closure (X ∪ Y))ᶜ ≤ J μ (closure (omitted X Y i))ᶜ :=
  J_mono (Set.compl_subset_compl.mpr (closure_mono (omitted_subset X Y i)))

namespace Codes

variable (C : Codes μ X Y)

theorem ambient_c : Measurable C.c := C.measurable_c.mono (J_le μ _) le_rfl

theorem ambient_x (i : Fin 2) : Measurable (C.x i) := (C.measurable_x i).mono (J_le μ _) le_rfl

/-- The joint record of one slot. -/
def slot (i : Fin 2) (φ : Field 2) : Code × Code := (C.c φ,C.x i φ)

theorem measurable_slot (i : Fin 2) : Measurable[J μ (closure (omitted X Y i))ᶜ] (C.slot i) :=
  (C.measurable_c.mono (common_le μ X Y i) le_rfl).prodMk (C.measurable_x i)

/-- The two slots sampled independently given the common record. -/
def chart (s : Set (Code × (Fin 2 → Code))) (hs : MeasurableSet s) : Chart (Fin 2) Code Code :=
  Record.pairChart μ.toMeasure C.c C.x C.ambient_c C.ambient_x s hs

theorem integral_pair (s : Set (Code × (Fin 2 → Code))) (hs : MeasurableSet s)
    {F H : Code × Code → ℝ} (hF : Measurable F) (bF : ∀ z, |F z| ≤ 1)
    (hH : Measurable H) (bH : ∀ z, |H z| ≤ 1) :
    ∫ z, F (z.1,z.2 0) * H (z.1,z.2 1) ∂(C.chart s hs).law =
      ∫ φ, (μ.toMeasure[fun φ => F (C.slot 0 φ) | J μ (closure (X ∪ Y))ᶜ]) φ *
        (μ.toMeasure[fun φ => H (C.slot 1 φ) | J μ (closure (X ∪ Y))ᶜ]) φ ∂μ.toMeasure :=
  Record.pair_integral μ.toMeasure (J_le μ _) C.measurable_c C.generates_c C.ambient_x hs hF bF hH bH

end Codes

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}

/-- A bounded function of an exterior record is the limit of readings that
avoid the region, up to a null set of fields. -/
theorem exists_reads (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {D : Set ℂ} (hD : Regular ρ ν μ π G a D)
    {F : Field 2 → ℝ} (hF : Measurable[J μ (closure D)ᶜ] F) (bF : ∀ φ, |F φ| ≤ 1) :
    ∃ b f, Reads ρ π G a U D b f ∧ f =ᵐ[μ.toMeasure] F := by
  obtain ⟨b,hb,hlim⟩ := Predict.recover r hν hS ha hl hn hD hF bF
  have hi : Integrable F μ.toMeasure :=
    (MemLp.of_bound (hF.mono (J_le μ _) le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (bF φ)) : MemLp F 1 μ.toMeasure).integrable le_rfl
  obtain ⟨w,hw,hFw⟩ := Footprint.Approximation.read_completed hi zeroRecord_le
    (hF.stronglyMeasurable.aestronglyMeasurable.mono (Footprint.J_le_zeroRecord μ _))
  have he : clip ∘ w =ᵐ[μ.toMeasure] F := by
    filter_upwards [hFw] with φ h
    rw [Function.comp_apply,← h]
    exact clip_eq (bF φ)
  refine ⟨b,clip ∘ w,⟨.of_forall hb,measurable_clip.comp hw.measurable,fun _ => clip_bound _,?_⟩,he⟩
  refine (hlim.limit.mono_left hu).congr fun i => integral_congr_ae ?_
  filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp he] with ξ hξ
  rw [show (clip ∘ w) (G ξ) = F (G ξ) from hξ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
