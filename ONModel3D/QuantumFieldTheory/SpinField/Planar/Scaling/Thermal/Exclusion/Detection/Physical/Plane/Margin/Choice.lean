module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin.Inner

/-! A finite pair of magnetic labels may be followed by an arbitrary
stochastic map, varying with the lattice spacing. Its single-outcome
density is recovered from the same tests as the original labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Collar
open Wall (vacuum Pair)
open Wall.Separation (Window fieldMeasure)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Block.Joint (unit_memLp)
open Recovery.Smooth
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)} {hK : IsCompact K} {s t : ℝ}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {D : ι → Set Site} {X : ι → Reading} {y : Field 2 → ℝ}
    {F : Field 2 →ᵇ ℝ} {P : ι → Pair} {Z : ι → Reading}
    {W : Ultrafilter ι} {R : ι → Set Site}
open scoped Classical

variable {α : Type*} [Fintype α] {key : ι → SpinConfiguration 2 → α} {y : ι → α → ℝ}

def flag (key : ι → SpinConfiguration 2 → α) (k : α) (i : ι) (σ : SpinConfiguration 2) : ℝ :=
  if key i σ = k then 1 else 0

omit [Fintype α] in
private theorem partial_sum {B : Finset α} (hx : ∀ k i, Valid (flag key k i))
    (hy : ∀ i k, y i k ∈ Set.Icc (0:ℝ) 1) (i) :
    Valid (fun σ => ∑ k ∈ B, y i k * flag key k i σ) := by
  refine ⟨Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (hx k i).1,fun σ => ?_⟩
  by_cases h : key i σ ∈ B
  · simpa [flag,h,mul_ite] using hy i (key i σ)
  simp [flag,h,mul_ite]

theorem Passes.choose (hh : ∀ k, Passes h W j D P (flag key k))
    (hx : ∀ k i, Valid (flag key k i)) (hy : ∀ i k, y i k ∈ Set.Icc (0:ℝ) 1) :
    Passes h W j D P (fun i σ => y i (key i σ)) := by
  suffices ∀ B : Finset α, Passes h W j D P (fun i σ => ∑ k ∈ B, y i k * flag key k i σ) by
    simpa [flag,mul_ite] using this Finset.univ
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro X _ _ _ _
    simp
  | @insert k B hk ih =>
    simp only [Finset.sum_insert hk]
    have hm : Set.Icc (0:ℝ) 1 ∈ W.map (fun i => y i k) :=
      Ultrafilter.mem_map.mpr (Eventually.of_forall fun i => hy i k)
    obtain ⟨b,_,hb⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
    exact (hh k).mul_add ih (hx k) (partial_sum hx hy) (a := fun i => y i k) (b := b) hb

theorem outcome (hp : ∀ k, Passes h W j D P (flag key k)) (hx : ∀ k i, Valid (flag key k i))
    (hy : ∀ i k, y i k ∈ Set.Icc (0:ℝ) 1)
    (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j (W : Filter ι) atTop) (hf : Forecast h W j t D R)
    (hm : ∀ᶠ i in (W : Filter ι), 0 < ((fieldMeasure (P i)).mass : ℝ)) :
    InnerDensity h W j t D (sourceScale ∘ P)
      (fun i σ => unitSource (P i) σ * y i (key i σ)) := by
  have ho := Passes.choose hp hx (y := fun _ _ => 1) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  refine (Passes.choose hp hx hy).inner r hν hS hj hf ?_ hm (ho.dominates hS hj)
  simpa [flag,mul_ite] using partial_sum (B := Finset.univ) hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin
end
