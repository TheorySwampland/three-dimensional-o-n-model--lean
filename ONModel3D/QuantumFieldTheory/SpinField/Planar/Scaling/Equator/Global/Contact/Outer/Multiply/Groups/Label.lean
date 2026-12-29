module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Score
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Strongly recovered functions of the rectangle record have
representatives on the exact lattice observations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory Filter Critical
open Recovery.Plane (Realization)
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Transport (embedded)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Redraw (flag)
open Redraw.Score (pick pick_fiber pick_square)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {F : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (R : Realization ρ ν.toMeasure μ π G (fun n => field F z (a n)))
    {U : Set ℂ}

/-- Lift a real observable to exact planar records on the original lattice. -/
theorem rectangleRecord_square (h : Expands R) (hU : IsOpen U) {f : Field 2 → ℝ}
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

/-- The original-lattice readout converges on every indicator of the finite label. -/
theorem rectangleRecord_label (h : Expands R) (hU : IsOpen U)
    {I : Type*} [Fintype I] [DecidableEq I] {L : Field 2 → I}
    (hL : ∀ i, MeasurableSet[rectangleRecord μ U] (L ⁻¹' {i})) :
    ∃ A : ℕ → SpinConfiguration 2 → I,
      (∀ n i, MeasurableSet[sampledInformation (a n) U] (A n ⁻¹' {i})) ∧
      ∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (L (G x))) := by
  let _ : IsProbabilityMeasure ρ := ⟨by
    have he := Measure.map_apply (μ := ρ) (R.mesh 0).measurable (s := Set.univ) MeasurableSet.univ
    rw [(R.mesh 0).map_eq, Set.preimage_univ] at he
    simpa only [measure_univ] using he.symm⟩
  have hm (i : I) : Measurable[rectangleRecord μ U] (fun φ => flag i (L φ)) :=
    Measurable.ite (hL i) measurable_const measurable_const
  have hi (i : I) : MemLp (fun φ => flag i (L φ)) 2 μ.toMeasure := by
    refine MemLp.of_bound ((hm i).mono (rectangleRecord_le μ U) le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => ?_)
    unfold flag
    split_ifs <;> norm_num
  choose p hp hS using fun i => rectangleRecord_square R h hU (hm i) (hi i)
  let A (n : ℕ) (ω : SpinConfiguration 2) := pick (L 0) (fun i => p i n ω)
  refine ⟨A,fun n => pick_fiber (L 0) (fun ω i => p i n ω) (fun i => hp i n),?_⟩
  exact pick_square (L 0) (fun n i => ((hp i n).mono (Recovery.Cell.information_le _) le_rfl).comp
    (R.mesh n).measurable) hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
