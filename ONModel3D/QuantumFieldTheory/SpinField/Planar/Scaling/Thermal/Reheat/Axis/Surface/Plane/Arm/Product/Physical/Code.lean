module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Code

/-! Each exterior thermal reading is a function of the code for its slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Hole (Reading)
open scoped Topology
open Planar.Recovery.Plane.Arm.Collar (Reads Word Codes omitted)
open Planar.Recovery.Plane.Arm.Product (Code)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)

export Planar.Recovery.Plane.Arm.Product.Physical (one one_reads op_one)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2} {β : ℕ → Length.Band}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

include r hu in
/-- The limit of a one-sided reading is a function of the code of its slot. -/
theorem code_reads {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2)
    (hr : Opening.Regular ρ β μ π G a (omitted X Y i)) {b : ℕ → Reading} {f : Field 2 → ℝ}
    (hb : Reads ρ π G a U (omitted X Y i) b f) :
    ∃ F : Code → ℝ, Measurable F ∧ (∀ c, |F c| ≤ 1) ∧ f =ᵐ[μ.toMeasure] F ∘ C.x i := by
  have hm : MemLp f 2 μ.toMeasure :=
    MemLp.of_bound (hb.2.1.mono zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb.2.2.1 φ))
  have hJ := Action.strong_record r hu hr hm b hb.1 hb.2.2.2
  obtain ⟨F, hF, bF, hFx⟩ := (C.generates_x i).bounded (Footprint.J_le μ _)
    hJ.stronglyMeasurable_mk.measurable zero_le_one
    (hJ.ae_eq_mk.mono fun φ hφ => by rw [← hφ]; exact hb.2.2.1 φ)
  exact ⟨F, hF, bF, hJ.ae_eq_mk.trans hFx⟩

include r hu in
theorem exists_first {X Y : Set ℂ} (C : Codes μ X Y) (hr : Opening.Regular ρ β μ π G a Y) {b : ℕ → Reading}
    {f : Field 2 → ℝ} (hb : Reads ρ π G a U Y b f) {c : ℕ → Reading} {g : Field 2 → ℝ}
    (hr' : Opening.Regular ρ β μ π G a X) (hc : Reads ρ π G a U X c g) :
    ∃ w : Word ρ π G a U C, w.b = b ∧ w.c = c := by
  obtain ⟨F, hF, bF, hf⟩ := code_reads r hu C 0 hr hb
  obtain ⟨H, hH, bH, hg⟩ := code_reads r hu C 1 hr' hc
  exact ⟨⟨b, c, F ∘ Prod.snd, H ∘ Prod.snd, hF.comp measurable_snd, hH.comp measurable_snd,
    fun _ => bF _, fun _ => bH _, f, g, hb, hc, hf, hg⟩, rfl, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical
end
