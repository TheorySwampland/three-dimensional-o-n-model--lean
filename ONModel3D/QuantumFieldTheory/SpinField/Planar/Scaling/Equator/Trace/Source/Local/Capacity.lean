module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Gram

/-! The normalized spin moment bound at twice the magnetic order
controls any signed coefficient dominated by the sampled word.
The bound is uniform in the observation region and the component
labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate (mass_bound summable_term)
open Selection.Observation.Estimate renaming weight → testWeight
open Selection.Observation.Lattice (term)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}

def Capacity (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Fin n → RealTest)
    (C : ℝ) : Prop :=
  ∀ (a : Spacing) (D : Finset Site) (l : Fin n → Fin 2) (b : (Fin n → Site) → ℝ)
    (L : ℝ), 0 ≤ L → (∀ x, |b x| ≤ L * |testWeight ν a f x|) →
      size ν (polynomial D l b) ≤ C * L

private theorem weight_double (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (f : Fin n → RealTest) (x y : Fin n → Site) :
    testWeight ν a (Fin.append f f) (Fin.append x y) =
      testWeight ν a f x * testWeight ν a f y := by
  unfold testWeight
  rw [Fin.prod_univ_add (a := n) (b := n)]
  simp only [Fin.append_left, Fin.append_right]

theorem capacity (hν : IsFreeBoundaryState betaChi ν) (f : Fin n → RealTest) :
    ∃ C : ℝ, 0 ≤ C ∧ Capacity ν f C := by
  obtain ⟨B, hB, hb⟩ := mass_bound hν (Fin.append f f)
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro a D l b L hL he
  let g := term ν a (Fin.append l l) (Fin.append f f)
  have hg : (∑ z, |g (doubled (n := n) D z)|) ≤ B := by
    have h := ((summable_term (Fin.append l l) (Fin.append f f) ν a).abs.sum_le_tsum
      (Finset.univ.map (doubled (n := n) D)) fun _ _ => abs_nonneg _).trans (hb a _)
    rw [Finset.sum_map] at h
    exact h
  rw [size, gram, ← Real.sqrt_sq hL, ← Real.sqrt_mul hB]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun z =>
    |g (doubled (n := n) D z)| * L ^ 2) ?_).trans ?_)
  · intro z _
    let x := tupleEmbedding n D z.1
    let y := tupleEmbedding n D z.2
    let R := spinMoment ν (Fin.append l l) (Fin.append x y)
    change b x * b y * R ≤ |testWeight ν a (Fin.append f f) (Fin.append x y) * R| * L ^ 2
    refine (le_abs_self _).trans ?_
    rw [weight_double, abs_mul, abs_mul, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (he x) (he y) (abs_nonneg _) (by positivity)) (abs_nonneg R)).trans_eq
        (by ring)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)

theorem size_sum {ι : Type*} (s : Finset ι) (X : ι → Observable)
    (h : ∀ i, Continuous (X i)) :
    size ν (fun σ => ∑ i ∈ s, X i σ) ≤ ∑ i ∈ s, size ν (X i) :=
  Current.Lattice.Net.Assemble.size_sum (ρ := ν.toMeasure) (f := X) s fun i _ =>
    (h i).memLp_of_hasCompactSupport (.of_compactSpace _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
