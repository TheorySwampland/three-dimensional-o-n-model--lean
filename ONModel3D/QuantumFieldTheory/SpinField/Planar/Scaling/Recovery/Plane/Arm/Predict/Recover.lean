module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Recover.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull

/-! A transported exterior footprint is realized strongly by bounded
true-angle readings supported outside the same hole on every mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict

open Critical Scaling Filter MeasureTheory StatisticalMechanics Set
open NonGaussian (betaChi)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane (Realization Transports)
open Equator.Contact.Outer.Multiply.Rows (diagonal_square)
open Recovery.Plane.Contact (planePosition sampledInformation)
open Recovery.Plane.Footprint (J_le_zeroRecord)
open Recovery.Plane.Footprint.Approximation (read_completed)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Pull (measurable_value memLp_value)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}

/-- A unit real observable of a transported exterior footprint is the
ordinary mean-square limit of finite true-angle tables outside the hole. -/
theorem recover (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {Y : Set ℂ} (hY : Transports ρ ν.toMeasure μ π G
      (fun i => sampledInformation (a i) Yᶜ) (Footprint.J μ (closure Y)ᶜ))
    {f : Field 2 → ℝ} (hf : Measurable[Footprint.J μ (closure Y)ᶜ] f) (hb : ∀ φ, |f φ| ≤ 1) :
    ∃ b : ℕ → Reading, (∀ i j, j ∈ (b i).s → planePosition (a i) j.1 ∉ Y) ∧
      Square ρ (fun i ξ => (b i).value (π i ξ)) (f ∘ G) := by
  let _ : IsProbabilityMeasure ρ := ⟨by
    have he := Measure.map_apply (μ := ρ) (r.mesh 0).measurable (s := Set.univ) MeasurableSet.univ
    rw [(r.mesh 0).map_eq,Set.preimage_univ] at he
    simpa only [measure_univ] using he.symm⟩
  have hi : MemLp f 2 μ.toMeasure :=
    MemLp.of_bound (hf.mono hY.limit le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hb φ))
  let x := hi.toLp f
  have hm : AEStronglyMeasurable[zeroRecord] f μ.toMeasure :=
    read_completed (hi.integrable one_le_two) zeroRecord_le
      (hf.stronglyMeasurable.aestronglyMeasurable.mono (J_le_zeroRecord μ _))
  have hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hm.congr hi.coeFn_toLp.symm)
  obtain ⟨b,hS₀⟩ := Action.reading r hν hS ha hl hn x hx (hi.coeFn_toLp.mono fun φ hφ => by
    change x φ = f φ at hφ
    rw [hφ]
    exact hb φ)
  have he := r.field.quasiMeasurePreserving.ae_eq_comp hi.coeFn_toLp
  have hS₁ : Square ρ (fun i ξ => (b i).value (π i ξ)) (f ∘ G) := by
    refine ⟨hS₀.fixed.ae_eq he,hS₀.varying,hS₀.limit.congr fun i => ?_⟩
    apply integral_congr_ae
    filter_upwards [he] with ξ hξ
    simp only [Function.comp_apply] at hξ ⊢
    rw [hξ]
  have hSq := hY.project hi (fun i => memLp_value (ν := ν) (b i)) hS₁
  rw [condExp_of_stronglyMeasurable hY.limit hf.stronglyMeasurable (hi.integrable one_le_two)] at hSq
  choose B hfit hB using fun i =>
    conditional_exterior_readings ν (measurable_value (b i)) (fun σ => (b i).le_one _)
      (a i) Y
  obtain ⟨k,hk⟩ := diagonal_square (I := Unit)
    (b := fun _ i l => (B i l).value)
    (a := fun _ i => ν.toMeasure[(b i).value | sampledInformation (a i) Yᶜ])
    (f := fun _ => f ∘ G) r.mesh (fun _ i => hB i) (fun _ => hSq)
  exact ⟨fun i => B i (k i),fun i => hfit i (k i),hk k le_rfl ()⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict
end
