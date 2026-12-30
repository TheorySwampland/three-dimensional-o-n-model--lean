module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm
import Mathlib.Tactic.Positivity

/-! Select the digit counts separately for each temperature. Transfer
the row errors to the common coupling space before comparing them to
the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Plane (block mem_block)
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Entry.Reveal (seen seen_le)
open Equator.Contact.Outer.Multiply (alignedPose rectangleRecord rectangleRecord_le sampledInformation_aligned)
open Scaling.Recovery.Plane.Arm.Exhaust (unit_memLp clip_square digits_real)
open Recovery.Plane.Transport (embedded)
open Recovery.Plane.Hole (Reading)
open Recovery.Block.Refresh (clip clip_bound measurable_clip)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}

theorem diagonal_square {Ω : Type*} [MeasurableSpace Ω] {ν : ℕ → Measure Ω} {π : ℕ → Ξ → Ω}
    {I : Type*} [Fintype I] {b : I → ℕ → ℕ → Ω → ℝ} {a : I → ℕ → Ω → ℝ} {f : I → Ξ → ℝ}
    (hπ : ∀ n, MeasurePreserving (π n) ρ (ν n))
    (hb : ∀ j i, Square (ν i) (b j i) (a j i)) (ha : ∀ j, Square ρ (fun i => a j i ∘ π i) (f j)) :
    ∃ d : ℕ → ℕ, ∀ k : ℕ → ℕ, d ≤ k → ∀ j,
      Square ρ (fun i => b j i (k i) ∘ π i) (f j) := by
  let u (j : I) (i l : ℕ) := ((hb j i).varying l).toLp (b j i l)
  let x (j : I) (i : ℕ) := (hb j i).fixed.toLp (a j i)
  let y (j : I) := (ha j).fixed.toLp (f j)
  let R (i : ℕ) := Lp.compMeasurePreservingₗᵢ ℝ (π i) (hπ i) (p := 2) (E := ℝ)
  have h (i : ℕ) : ∀ᶠ l in atTop, ∀ j, dist (u j i l) (x j i) < 1 / ((i:ℝ)+1) := by
    refine eventually_all.mpr fun j => ?_
    have hu : Tendsto (u j i) atTop (𝓝 (x j i)) :=
      (Recovery.Plane.Transport.tendsto_iff (fun l => ((hb j i).varying l).coeFn_toLp) (hb j i).fixed.coeFn_toLp).mpr
        (hb j i)
    exact (tendsto_iff_dist_tendsto_zero.mp hu).eventually_lt_const (by positivity)
  choose d hd using fun i => eventually_atTop.1 (h i)
  refine ⟨d,fun k hk j => ?_⟩
  have hy : Tendsto (fun i => R i (x j i)) atTop (𝓝 (y j)) :=
    (Recovery.Plane.Transport.tendsto_iff (fun i => embedded (hπ i) (hb j i).fixed.coeFn_toLp)
      (ha j).fixed.coeFn_toLp).mpr (ha j)
  apply (Recovery.Plane.Transport.tendsto_iff (fun i => embedded (hπ i) ((hb j i).varying (k i)).coeFn_toLp)
    (ha j).fixed.coeFn_toLp).mp
  apply tendsto_of_tendsto_of_dist hy
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  change dist (R i (x j i)) (R i (u j i (k i))) ≤ _
  rw [(R i).dist_map,dist_comm]
  exact (hd i (k i) (hk i) j).le

variable [IsProbabilityMeasure ρ] {t : ℕ → ℝ}

/-- Read any bounded real observable of the rectangle record on finite digits
of the same aligned lattice window, with an ordinary mean-square limit. -/
theorem rectangle_reading (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hi : Opening.Expands r) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {D : Set ℂ} (hD : Sweep.Window D) (ho : IsOpen D)
    {h : Field 2 → ℝ} (hh : Measurable[rectangleRecord μ D] h) (hb : ∀ φ, |h φ| ≤ 1) :
    ∃ b : ℕ → Reading,
      (∀ i j, j ∈ (b i).s → j.1 ∈ sites t alignedPose D i) ∧
      Square ρ (fun i ξ => (b i).value (π i ξ)) (h ∘ G) := by
  let A := sites t alignedPose D
  have hLp := unit_memLp (μ := μ.toMeasure) (hh.mono (rectangleRecord_le μ D) le_rfl) hb
  obtain ⟨p,hp,hS⟩ := rectangleRecord_square r hi ho hh hLp
  have hP (i : ℕ) : Measurable[seen ↑(A i)] (p i) := by
    rw [← sampledInformation_aligned he hD i]
    exact hp i
  have hcl (i : ℕ) : Measurable[seen ↑(A i)] (clip ∘ p i) :=
    measurable_clip.comp (hP i)
  have hm (i : ℕ) : Measurable (p i ∘ π i) :=
    ((hP i).mono (seen_le _) le_rfl).comp (r.mesh i).measurable
  have hSq := clip_square hS hm (fun ξ => hb (G ξ))
  choose e he' hSq' using fun i => digits_real (XY.freeState (β i)) (A i) (hcl i) (fun σ => clip_bound (p i σ))
  obtain ⟨k,hk⟩ := diagonal_square (ν := fun i => (XY.freeState (β i)).toMeasure) (I := Unit)
    (b := fun _ i l σ => e i l (Equator.Contact.Outer.Entry.observe (block l (A i)) σ))
    (a := fun _ i => clip ∘ p i) (f := fun _ => h ∘ G)
    r.mesh (fun _ i => hSq' i) (fun _ => hSq)
  let b (i : ℕ) : Reading := ⟨block (k i) (A i),e i (k i),he' i (k i)⟩
  exact ⟨b,fun _ _ hj => (mem_block.mp hj).1,hk k le_rfl ()⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust
end
