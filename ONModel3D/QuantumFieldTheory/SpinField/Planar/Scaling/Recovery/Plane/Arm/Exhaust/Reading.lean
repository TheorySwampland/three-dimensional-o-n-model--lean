module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Observe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Risk
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! A bounded observable of a rectangular magnetic record has mean-square
representatives on finite true-angle tables in the aligned window. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (block mem_block)
open Equator.Plane.Bridge.Bits (table)
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Entry (observe_comap)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane (Realization)
open Equator.Contact.Outer.Entry.Reveal (seen seen_le digits)
open Equator.Contact.Outer.Multiply (alignedPose rectangleRecord rectangleRecord_le
  rectangleRecord_square sampledInformation_aligned)
open Equator.Contact.Outer.Multiply.Rows (diagonal_square)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Hole (Reading)
open Recovery.Block.Refresh (clip clip_bound clip_eq measurable_clip clip_ae)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)

private theorem clip_distance (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    |clip x - y| ≤ |x-y| := by
  nth_rw 1 [← clip_eq hy]
  unfold clip
  rw [max_comm (-1) (min 1 x),max_comm (-1) (min 1 y)]
  exact (abs_max_sub_max_le_abs _ _ _).trans
    (by simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (x-y))]
      using abs_min_sub_min_le_max (1:ℝ) x 1 y)

private theorem unit_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {h : Ω → ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ 1) :
    MemLp h 2 μ :=
  MemLp.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

private theorem clip_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : ℕ → Ω → ℝ} {h : Ω → ℝ} (hS : Square μ P h)
    (hm : ∀ i, Measurable (P i)) (hb : ∀ x, |h x| ≤ 1) :
    Square μ (fun i => clip ∘ P i) h := by
  have hv (i : ℕ) := unit_memLp (μ := μ) (measurable_clip.comp (hm i)) (fun x => clip_bound (P i x))
  refine ⟨hS.fixed,hv,squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun i => ?_) hS.limit⟩
  refine integral_mono (((hv i).sub hS.fixed).integrable_sq)
    (((hS.varying i).sub hS.fixed).integrable_sq) fun x => ?_
  exact sq_le_sq.mpr (clip_distance (P i x) (hb x))

private theorem digits_real (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Sweep.Site)
    {f : SpinConfiguration 2 → ℝ} (hf : Measurable[seen ↑A] f) (hb : ∀ σ, |f σ| ≤ 1) :
    ∃ e : ∀ k, UniqueCFT.Entropy.Pattern (block k A) → ℝ, (∀ k w, |e k w| ≤ 1) ∧
      Square ν.toMeasure (fun k σ => e k (Equator.Contact.Outer.Entry.observe (block k A) σ)) f := by
  let D (k : ℕ) := table (block k A)
  have hm := hf.mono (seen_le _) le_rfl
  have hl := unit_memLp (μ := ν.toMeasure) hm hb
  have hc : Square ν.toMeasure (fun _ => f ∘ id) (f ∘ id) := by
    refine ⟨hl,fun _ => hl,?_⟩
    simp
  let P (k : ℕ) := ν.toMeasure[f | D k]
  have ht := (digits ν.toMeasure A).project hl (fun _ => hl) hc
  rw [condExp_of_stronglyMeasurable (seen_le _) hf.stronglyMeasurable
    (hl.integrable one_le_two)] at ht
  have htable (k : ℕ) : ∃ e : UniqueCFT.Entropy.Pattern (block k A) → ℝ, P k = e ∘ Equator.Contact.Outer.Entry.observe (block k A) := by
    have hp : Measurable[D k] (P k) := stronglyMeasurable_condExp.measurable
    rw [show D k = MeasurableSpace.comap (Equator.Contact.Outer.Entry.observe (block k A)) inferInstance from
      (observe_comap _).symm] at hp
    obtain ⟨g,_,hg⟩ := hp.exists_eq_measurable_comp
    exact ⟨g,hg⟩
  choose e he using htable
  let e' (k : ℕ) (w : UniqueCFT.Entropy.Pattern (block k A)) := clip (e k w)
  have heq (k : ℕ) : (fun σ => e' k (Equator.Contact.Outer.Entry.observe (block k A) σ)) =ᵐ[ν.toMeasure] P k := by
    have h := clip_ae (μ := ν.toMeasure) ((digits ν.toMeasure A).le k) hm hb
    filter_upwards [h] with σ hσ
    change clip (P k σ) = P k σ at hσ
    change clip (e k (Equator.Contact.Outer.Entry.observe (block k A) σ)) = P k σ
    rw [← show P k σ = e k (Equator.Contact.Outer.Entry.observe (block k A) σ) from
      congrFun (he k) σ]
    exact hσ
  refine ⟨e',fun k w => clip_bound _,ht.fixed,fun k => (ht.varying k).ae_eq (heq k).symm,?_⟩
  apply ht.limit.congr
  intro k
  apply integral_congr_ae
  filter_upwards [heq k] with σ hσ
  simp only [Function.comp_apply,id_eq,hσ,P,D]

@[expose] public section

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {t : ℕ → ℝ}

/-- Read any bounded real observable of the rectangle record on finite digits
of the same aligned lattice window, with an ordinary mean-square limit. -/
theorem rectangle_reading (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hi : Expands r) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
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
  choose e he' hSq' using fun i => digits_real ν (A i) (hcl i) (fun σ => clip_bound (p i σ))
  obtain ⟨k,hk⟩ := diagonal_square (I := Unit)
    (b := fun _ i l σ => e i l (Equator.Contact.Outer.Entry.observe (block l (A i)) σ))
    (a := fun _ i => clip ∘ p i) (f := fun _ => h ∘ G)
    r.mesh (fun _ i => hSq' i) (fun _ => hSq)
  let b (i : ℕ) : Reading := ⟨block (k i) (A i),e i (k i),he' i (k i)⟩
  exact ⟨b,fun _ _ hj => (mem_block.mp hj).1,hk k le_rfl ()⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust
