module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Pair

/-! A full reflected word bounds the covariance of either component. The reflected list contains all labels, including the neutral and empty words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word

open Filter MeasureTheory ProbabilityTheory Threshold Dipole
open StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 Normal shift)
open scoped ComplexConjugate Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q : ι → Label} {s : κ → Label} {x : ι → Site} {y : κ → Site} {R v : ℕ}
    {n : Normal} {d : ℤ} {C t η : ℝ}

def Above (n : Normal) (d : ℤ) (x : ι → Site) := ∀ i, d ≤ n.ht (x i)

def diagonal (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (n : Normal) (d : ℤ) (q : ι → Label) (x : ι → Site) :=
  kernel ν R (Sum.elim q (Label.flip ∘ q)) (Sum.elim x (n.mirror d ∘ x))

omit [Fintype ι] in
theorem Above.support (h : Above n d x) : Set.range x ⊆ {u | d ≤ n.ht u} := by
  rintro _ ⟨a,rfl⟩
  exact h a

theorem Above.nonneg (h : Above n d x) (hν : IsFreeBoundaryState betaChi ν)
    (R : ℕ) (q : ι → Label) (b : Bool) :
    0 ≤ n.pair ν.toMeasure d (part ν R q x b) (part ν R q x b) 0 :=
  n.pair_nonneg (reflected hν).1 (Set.finite_range x) h.support (local_part ..) _

theorem Above.score (_h : Above n d x) (hν : IsFreeBoundaryState betaChi ν)
    (R : ℕ) (q : ι → Label) (b : Bool) :
    n.pair ν.toMeasure d (part ν R q x b) (part ν R q x b) 0 ≤
      score ν R q q x (n.mirror d ∘ x) b := by
  have he := score_eq hν R n d 0 q q x x b
  simp only [Nat.cast_zero,sub_zero] at he
  rw [he]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

theorem Above.bound (h : Above n d x) (hν : IsFreeBoundaryState betaChi ν)
    (R : ℕ) (q : ι → Label) (b : Bool) :
    n.pair ν.toMeasure d (part ν R q x b) (part ν R q x b) 0 ≤
      diagonal ν R n d q x := by
  rw [diagonal,joined]
  exact (h.score hν R q b).trans (by
    cases b
    · exact le_add_of_nonneg_left ((h.nonneg hν R q true).trans (h.score hν ..))
    exact le_add_of_nonneg_right ((h.nonneg hν R q false).trans (h.score hν ..)))

theorem compare (hν : IsFreeBoundaryState betaChi ν)
    (hx : Above n d x) (hy : Above n d y) (q : ι → Label) (s : κ → Label)
    (R j t : ℕ) (b : Bool) :
    |score ν R q s x (n.mirror (d-j) ∘ y) b -
      score ν R q s x (n.mirror (d-↑(j+t)) ∘ y) b| ≤
        (t:ℝ)/(2*j+1) * Real.sqrt (diagonal ν R n d q x * diagonal ν R n d s y) := by
  rw [score_eq hν,score_eq hν,add_sub_add_right_eq_sub]
  refine (n.pair_diff_span_le (reflected hν).1 (Set.finite_range x) hx.support
    (Set.finite_range y) hy.support (local_part ..) (local_part ..) j t).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul
    (hx.bound hν R q b) (hy.bound hν R s b) (hy.nonneg hν ..) (kernel_nonneg hν ..))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word
end
