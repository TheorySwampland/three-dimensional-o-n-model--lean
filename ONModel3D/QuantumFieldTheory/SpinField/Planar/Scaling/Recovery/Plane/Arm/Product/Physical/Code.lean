module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Code
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Strict

/-! One-sided readings as functions of the codes, and the action of such
functions on the physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le)
open Hole (Reading)
open Collar (Reads Codes Word Joint omitted)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

/-- The constant reading. -/
def one : Reading := ⟨∅, fun _ => 1, fun _ => (abs_one).le⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {a : ℕ → Spacing} {U : Ultrafilter ℕ} {μ : FieldLaw 2}

theorem one_reads (D : Set ℂ) : Reads ρ π G a U D (fun _ => one) (fun _ => 1) := by
  refine ⟨.of_forall fun _ k hk => absurd hk (Finset.notMem_empty k), measurable_const,
    fun _ => (abs_one).le, ?_⟩
  have h (i : ℕ) : ∫ ξ, (one.value (π i ξ) - 1)^2 ∂ρ = 0 := by
    simp only [show ∀ σ, one.value σ = 1 from fun _ => rfl, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero]
  simp only [h]
  exact tendsto_const_nhds

theorem op_one (V : Ultrafilter Index) : Magnetic.op V (fun _ => one) = 1 := by
  refine Light.Ultra.operator_ext V fun x => ?_
  rw [Magnetic.op, Light.Ultra.operator_vector]
  refine Light.Ultra.vector_eq V (.of_forall fun p => PiLp.ext fun w => ?_)
  change (Law.row (fun p => one.wave p) p (x.val p)) w = _
  rw [Law.row_apply, show one.wave p w = 1 by
    rw [Reading.wave, dite_eq_left (show one.s ⊆ Light.Patch.total p from Finset.empty_subset _)]
    rfl, Complex.ofReal_one, one_mul]

variable [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hu : (U : Filter ℕ) ≤ atTop)

include r hu in
/-- The limit of a one-sided reading is a function of the code of its slot. -/
theorem code_reads {X Y : Set ℂ} (C : Codes μ X Y) (i : Fin 2)
    (hr : Regular ρ ν μ π G a (omitted X Y i)) {b : ℕ → Reading} {f : Field 2 → ℝ}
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
theorem exists_first {X Y : Set ℂ} (C : Codes μ X Y) (hr : Regular ρ ν μ π G a Y) {b : ℕ → Reading}
    {f : Field 2 → ℝ} (hb : Reads ρ π G a U Y b f) {c : ℕ → Reading} {g : Field 2 → ℝ}
    (hr' : Regular ρ ν μ π G a X) (hc : Reads ρ π G a U X c g) :
    ∃ w : Word ρ π G a U C, w.b = b ∧ w.c = c := by
  obtain ⟨F, hF, bF, hf⟩ := code_reads r hu C 0 hr hb
  obtain ⟨H, hH, bH, hg⟩ := code_reads r hu C 1 hr' hc
  exact ⟨⟨b, c, F ∘ Prod.snd, H ∘ Prod.snd, hF.comp measurable_snd, hH.comp measurable_snd,
    fun _ => bF _, fun _ => bH _, f, g, hb, hc, hf, hg⟩, rfl, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical
end
