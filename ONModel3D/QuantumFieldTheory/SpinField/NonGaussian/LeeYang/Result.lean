module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Lattice.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Selection

/-!
# The single-direction fourth-order criterion

The free state, normalization, mesh and limiting random field are fixed
throughout. The estimate of os/gaussian.md (1) holds for each nonnegative
window, before imposing any diagonal Wick equality. It suffices to impose
that equality on the window under consideration to get its moments.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

open Critical Filter MeasureTheory QFTInfra.WightmanAxiom

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing} {μ : FieldLaw 2}
  {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {e : SpinSpace 2} {f : RealTest}

/-- Raw moments in one common spin direction. -/
def projectedMoment (μ : FieldLaw 2) (e : SpinSpace 2) (f : RealTest) (n : ℕ) : ℝ :=
  ∫ ω, (ω (directionalTest e f)) ^ n ∂μ.toMeasure

theorem axis_approximation (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hf : ∀ x, 0 ≤ f x) :
    HasSplitApproximation (projectedMoment μ (EuclideanSpace.single 0 1) f) :=
  limit_of_admits HasSplitApproximation isClosed_hasSplitApproximation
    (fun h _ hc => approximation_of_admits h hc) hν hF ha hl hf

theorem projectedMoment_eq_axis (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (he : ‖e‖ = 1) (f : RealTest) :
    projectedMoment μ e f = projectedMoment μ (EuclideanSpace.single 0 1) f := by
  have hs := Mesh.input_of_free hν
  have ht : ∀ᶠ j in atTop, F (a j) = latticeField
      (varianceUnit ν hs.positive.twoPoint_nonneg) (a j) :=
    (Tendsto.eventually_le_const zero_lt_one ha).mono fun _ hj =>
      Mesh.normalized_eq hF hs.normalized hj
  funext n
  simpa only [projectedMoment, mixedMoment, Fin.prod_const, directionalTest, componentTest] using
    Ratio.limit_mixedMoment_eq_component hs.symmetric ht hl 0 he (f := fun _ : Fin n => f)
      (g := fun _ => directionalTest e f) (fun _ _ => rfl)

theorem projected_approximation (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (he : ‖e‖ = 1) (hf : ∀ x, 0 ≤ f x) :
    HasSplitApproximation (projectedMoment μ e f) := by
  rw [projectedMoment_eq_axis hν hF ha hl he]
  exact axis_approximation hν hF ha hl hf

theorem projected_cumulant_four (h : HasSplitApproximation (projectedMoment μ e f)) :
    cumulant (projectedMoment μ e f) 4 = fourthCumulant μ e (fun _ => f) := by
  rw [h.cumulant_four, fourthCumulant_repeat]
  rfl

/-- The quantitative bound on the prescribed limit. In particular no
subsequence is taken after a test or its cumulant order is specified. -/
theorem projected_cumulant_bound (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (he : ‖e‖ = 1) (hf : ∀ x, 0 ≤ f x) {k : ℕ} (hk : 2 ≤ k) :
    |cumulant (projectedMoment μ e f) (2*k)| ≤ ((2*k).factorial : ℝ) / k *
      (-fourthCumulant μ e (fun _ => f) / 12) ^ ((k : ℝ) / 2) := by
  have h := projected_approximation hν hF ha hl he hf
  rw [← projected_cumulant_four h]
  exact h.cumulant_bound hk

theorem projected_cumulant_zero (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (he : ‖e‖ = 1) (hf : ∀ x, 0 ≤ f x) (h4 : fourthCumulant μ e (fun _ => f) = 0)
    {n : ℕ} (hn : 3 ≤ n) : cumulant (projectedMoment μ e f) n = 0 := by
  have h := projected_approximation hν hF ha hl he hf
  exact h.cumulant_zero ((projected_cumulant_four h).trans h4) hn

theorem projected_even_moment (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (he : ‖e‖ = 1) (hf : ∀ x, 0 ≤ f x) (h4 : fourthCumulant μ e (fun _ => f) = 0)
    (k : ℕ) :
    projectedMoment μ e f (2*k) =
      ((2*k).factorial : ℝ) / (2^k * k.factorial) * projectedMoment μ e f 2 ^ k := by
  have h := projected_approximation hν hF ha hl he hf
  exact h.even_moment ((projected_cumulant_four h).trans h4) k

/-- The same diagonal hypothesis gives this recurrence on every
nonnegative window, including the zero window. -/
theorem moment_step_of_diagonal (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hl : IsSpinLimit ν F a μ M W) (hd : DiagonalWick μ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    (∫ ω, (ω (componentTest 0 f))^(n+2) ∂μ.toMeasure) =
      ((n : ℝ)+1) * (∫ ω, (ω (componentTest 0 f))^2 ∂μ.toMeasure) *
        (∫ ω, (ω (componentTest 0 f))^n ∂μ.toMeasure) := by
  have h := axis_approximation hν hF hl.mesh hl.convergence hf
  exact h.moment_step ((projected_cumulant_four h).trans (hd f hf)) n

theorem even_moment_of_diagonal (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hl : IsSpinLimit ν F a μ M W) (hd : DiagonalWick μ) (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    (∫ ω, (ω (componentTest 0 f))^(2*k) ∂μ.toMeasure) =
      ((2*k).factorial : ℝ) / (2^k * k.factorial) *
        (∫ ω, (ω (componentTest 0 f))^2 ∂μ.toMeasure)^k := by
  have h := axis_approximation hν hF hl.mesh hl.convergence hf
  exact h.even_moment ((projected_cumulant_four h).trans (hd f hf)) k

/-- Odd moments vanish already before the fourth-order test. -/
theorem odd_moment (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hl : IsSpinLimit ν F a μ M W) (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    (∫ ω, (ω (componentTest 0 f))^(2*k+1) ∂μ.toMeasure) = 0 :=
  (axis_approximation hν hF hl.mesh hl.convergence hf).odd k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end
