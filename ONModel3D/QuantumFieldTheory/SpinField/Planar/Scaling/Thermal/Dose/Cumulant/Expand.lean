module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Part

/-! The exact critical kernel after collecting all within-group
cumulant cancellations. At most one corrected word remains per group.
The product of crossing cumulants is independent of the spin sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open StatisticalMechanics.PhaseDiagram (LatticeBond)
open MeasureTheory Forest Finset

abbrev Label (n : ℕ) := Fin n ⊕ Fin 2

variable {L : Type} [DecidableEq L] [Fintype L] {M R K n : ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {x : Label n → LatticeBond}

/-- The labels in the first summand carry thermal variables. -/
abbrev heat (i : Label n) : Prop := i.isLeft = true

theorem inl_labels (n : ℕ) :
    (univ : Finset (Label n)).filter heat = univ.map Function.Embedding.inl := by
  ext i
  cases i <;> simp [heat]

def remainder (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (x : Label n → LatticeBond) (g : Label n → L) (s : Finset (Label n))
    (σ : SpinConfiguration 2) : ℝ :=
  ∏ l, corrected ν T M R K x ((residual g s l).filter heat) σ

def projection (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (x : Label n → LatticeBond) (g : Label n → L) (s : Finset (Label n)) (flag : Bool) : ℝ :=
  ∫ σ, remainder ν T M R K x g s σ * magnetic ν R flag (x ∘ Sum.inr) σ ∂ν.toMeasure

theorem expand_word (K : ℕ) (g : Label n → L) (σ : SpinConfiguration 2) :
    word (vacuum ν T M R K) (fun e => thermal ν T M R e σ) n (x ∘ Sum.inl) =
      ∑ q ∈ choices g heat K, (∏ A ∈ q.2.parts, -block ν T M R x A) *
        remainder ν T M R K x g q.1 σ := by
  have h := expand (block ν T M R x) (fun i => if heat i then thermal ν T M R (x i) σ else 1)
    g heat K
  simp_rw [wick_restrict] at h
  rw [inl_labels] at h
  rw [word_corrected]
  exact (corrected_map ν T M R K x univ Function.Embedding.inl σ).symm.trans h

theorem expand_kernel (K : ℕ) (g : Label n → L) (flag : Bool) :
    kernel ν T M R (vacuum ν T M R K) n flag x =
      ∑ q ∈ choices g heat K, (∏ A ∈ q.2.parts, -block ν T M R x A) *
        projection ν T M R K x g q.1 flag := by
  have hc (s : Finset (Label n)) : Continuous (remainder ν T M R K x g s) :=
    continuous_finsetProd _ fun _ _ => continuous_corrected _ _ _ _ _ _ _
  have hi (q : Choice (Label n)) :
      Integrable (fun σ => (∏ A ∈ q.2.parts, -block ν T M R x A) *
        remainder ν T M R K x g q.1 σ * magnetic ν R flag (x ∘ Sum.inr) σ) ν.toMeasure :=
    ((continuous_const.mul (hc _)).mul (continuous_magnetic _ _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold kernel
  simp_rw [expand_word K g, sum_mul]
  rw [integral_finsetSum _ fun q _ => hi q]
  simp only [mul_assoc,integral_const_mul,projection]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
