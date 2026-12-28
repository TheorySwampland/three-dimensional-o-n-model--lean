module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Exterior

/-!
# The averaged bond against magnetic tests above a plane

A clipped average is replaced by its mean over a magnetic record. The
mean has a limit in the magnetic law, where a given bound for local
magnetic functions applies. The constant only involves the second
moment of the average, not the clipping level or the record.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory Recovery
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Sphere (Below mirrorSquare)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {q : Field 2 → ℝ} {a : Spacing} {N : ℝ}

/-- A bound for q against the functions of all finite records in the cube. -/
def Reads (μ : FieldLaw 2) (q : Field 2 → ℝ) (N : ℝ) : Prop :=
  ∀ (b : ℕ → Cut) (j : ℕ) (g : (Fin j → Bool) → ℝ), (∀ i, Recovery.Inside (b i).test) →
    ∀ A : ℝ, 0 ≤ A → (∫ ω, g (marks b j ω) ^ 2 ∂μ.toMeasure) ≤ A ^ 2 →
      |∫ ω, g (marks b j ω) * q ω ∂μ.toMeasure| ≤ A * N

/-- The averaged bond below the plane against a magnetic test above it. -/
def response (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (q : Field 2 → ℝ) (a : Spacing) (i : Fin 3) : ℝ :=
  ∫ σ, place (depth a) (bondSum (cubeSize a) i) σ * q (sampled z S a σ) ∂ν.toMeasure

theorem law_integral (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    {f : Field 2 → ℝ} (hf : Measurable f) :
    (∫ ω, f ω ∂(law ν S z a).toMeasure) = ∫ σ, f (sampled z S a σ) ∂ν.toMeasure := by
  rw [law, ProbabilityMeasure.toMeasure_map,
    integral_map (sampled_measurable hS z a).aemeasurable hf.aestronglyMeasurable]

theorem law_integrable (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    {f : Field 2 → ℝ} (hf : Measurable f) (hi : Integrable (fun σ => f (sampled z S a σ)) ν.toMeasure) :
    Integrable f (law ν S z a).toMeasure := by
  rw [law, ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hf.aestronglyMeasurable (sampled_measurable hS z a).aemeasurable]
  exact hi

/-- One spacing: the error is a sum of two small reflected remainders. -/
theorem decompose (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hq : Upper ν S z q) {b : ℕ → Cut} (hb : ∀ i, Recovery.Inside (b i).test) {j : ℕ}
    (ha : a.val < 1 / 2) {i : Fin 3} {Y : Observable} {g : (Fin j → Bool) → ℝ} {e B : ℝ}
    (he : 0 ≤ e) (hY : IsBoundedObservable Y) (hy : DependsOn Y (box (3 * cubeSize a) : Set Site))
    (hs : 0 < cubeSize a)
    (h₁ : mirrorSquare ν 0 (place (depth a) (bondSum (cubeSize a) i - Y)) ≤ e ^ 2)
    (h₂ : |mirrorSquare ν 0 (fun σ => place (depth a) Y σ - g (marks b j (sampled z S a σ)))| ≤ e ^ 2)
    (hB : (∫ σ, q (sampled z S a σ) ^ 2 ∂ν.toMeasure) ≤ B) :
    |response ν S z q a i -
      ∫ σ, g (marks b j (sampled z S a σ)) * q (sampled z S a σ) ∂ν.toMeasure| ≤
        2 * (e * Real.sqrt B) := by
  have hX := IsBoundedObservable.of_continuous (bondSum_continuous (cubeSize a) i)
  have hp {F : Observable} (hF : IsBoundedObservable F) :
      IsBoundedObservable (place (depth a) F) := by
    obtain ⟨C, hC⟩ := hF.2
    exact ⟨hF.1.comp (Measurable.of_eval fun _ => measurable_pi_apply _), C, fun σ => hC _⟩
  have hg : IsBoundedObservable fun σ => g (marks b j (sampled z S a σ)) :=
    ⟨(measurable_of_finite g).comp (marks_measurable hS z a j), ∑ s, |g s|, fun σ =>
      Finset.single_le_sum (f := fun s => |g s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)⟩
  have hF := hq.bounded a
  have b₁ : Below 0 (place (depth a) (bondSum (cubeSize a) i - Y)) :=
    below_cube (hp (hX.sub hY)) (place_local ha fun _ _ h =>
      congrArg₂ (· - ·) (bondSum_local hs i h) (hy h))
  have b₂ : Below 0 (fun σ => place (depth a) Y σ - g (marks b j (sampled z S a σ))) :=
    below_cube ((hp hY).sub hg) fun _ _ h =>
      congrArg₂ (· - ·) (place_local ha hy h) (congrArg g (marks_local hS z a hb j h))
  have r₁ := pairing_small hν b₁ hF (hq.above a) he h₁ hB
  have r₂ := pairing_small hν b₂ hF (hq.above a) he ((le_abs_self _).trans h₂) hB
  have i₁ := (b₁.1.mul hF).integrable ν
  have i₂ := (b₂.1.mul hF).integrable ν
  have i₃ := (hg.mul hF).integrable ν
  have hsum : response ν S z q a i =
      (∫ σ, place (depth a) (bondSum (cubeSize a) i - Y) σ * (q ∘ sampled z S a) σ ∂ν.toMeasure) +
      (∫ σ, (place (depth a) Y σ - g (marks b j (sampled z S a σ))) * (q ∘ sampled z S a) σ
        ∂ν.toMeasure) +
      ∫ σ, g (marks b j (sampled z S a σ)) * (q ∘ sampled z S a) σ ∂ν.toMeasure := by
    have i₄ : Integrable (fun σ =>
        place (depth a) (bondSum (cubeSize a) i - Y) σ * (q ∘ sampled z S a) σ +
        (place (depth a) Y σ - g (marks b j (sampled z S a σ))) * (q ∘ sampled z S a) σ)
        ν.toMeasure := i₁.add i₂
    rw [← integral_add i₁ i₂, ← integral_add i₄ i₃]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [place, Pi.sub_apply, Function.comp_apply]
    ring
  rw [hsum]
  refine (abs_le.mpr ⟨?_, ?_⟩)
  · have := (abs_le.mp r₁).1
    have := (abs_le.mp r₂).1
    simp only [Function.comp_apply] at *
    linarith
  · have := (abs_le.mp r₁).2
    have := (abs_le.mp r₂).2
    simp only [Function.comp_apply] at *
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
