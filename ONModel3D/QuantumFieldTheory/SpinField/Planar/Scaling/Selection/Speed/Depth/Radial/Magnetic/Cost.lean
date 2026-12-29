module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.ObservedTable

/-! The same positive pattern weight controls the word test, the
initial reading cost, and the finite visibility prefix of each moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Cost

open Filter Reference Meet.Reading Meet.Clipping
open scoped Topology

variable {A : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fix the visibility depth of each pattern before selecting its weight. -/
def depth (Λ : Exhaustion) (x : Letter.Pattern A) : ℕ :=
  (Λ.cover x.1).choose

theorem depth_covers (Λ : Exhaustion) (x : Letter.Pattern A) :
    x.1 ⊆ Λ.box (depth Λ x) :=
  (Λ.cover x.1).choose_spec

theorem choose [Fintype A] (B : Tests A E) (Λ : Exhaustion)
    (w₀ : ℕ → ℕ → ℝ) (P : Letter.Pattern A → ℝ) :
    ∃ c : Letter.Pattern A → ℝ,
      (∀ x, 0 < c x) ∧ (∀ x, c x ≤ 1) ∧ (∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) ∧
      Tendsto (fun x => c x * ‖B.word x.1 x.2‖) cofinite (𝓝 0) ∧
      (∀ x, c x * P x ≤ 1) ∧
      ∀ k, ∃ D ≥ (0:ℝ), ∀ x, c x * (∑ n ∈ Finset.range (depth Λ x), |w₀ k n|^k) ≤ D := by
  let g (k : ℕ) (x : Letter.Pattern A) := ∑ n ∈ Finset.range (depth Λ x), |w₀ k n|^k
  obtain ⟨β,hβ,hβ₁,hword,htail,hβg⟩ := Alphabet.weights B g
  let c (x : Letter.Pattern A) := β x/(1+|P x|)
  have hd (x : Letter.Pattern A) : 0 < 1+|P x| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hc (x : Letter.Pattern A) : 0 < c x := div_pos (hβ x) (hd x)
  have hsmall (x : Letter.Pattern A) : c x ≤ β x :=
    div_le_self (hβ x).le (le_add_of_nonneg_right (abs_nonneg _))
  have hdom (x : Letter.Pattern A) :
      c x * ‖B.word x.1 x.2‖ ≤ β x * ‖B.word x.1 x.2‖ :=
    mul_le_mul_of_nonneg_right (hsmall x) (norm_nonneg _)
  refine ⟨c,hc,fun x => (hsmall x).trans (hβ₁ x),fun x => (hdom x).trans (hword x),
    squeeze_zero (fun x => mul_nonneg (hc x).le (norm_nonneg _)) hdom htail,?_,?_⟩
  · intro x
    calc
      c x * P x ≤ c x * (1+|P x|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (hc x).le
      _ = β x := div_mul_cancel₀ _ (hd x).ne'
      _ ≤ 1 := hβ₁ x
  · intro k
    obtain ⟨D,hD,hg⟩ := hβg k
    refine ⟨D,hD,fun x => (mul_le_mul_of_nonneg_right (hsmall x) ?_).trans (hg x)⟩
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _

variable {ι : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ι} {a : ι → ℝ} {B : Tests A E} {Λ : Exhaustion}
    {z z' : ι → ℤ → Letters A} {Z₀ : ∀ s i, Sample B (z s i)}
    {c : Letter.Pattern A → ℝ} {w w₀ : ℕ → ℕ → ℝ}

/-- Each moment uses its own comparison constant, so the original
choice of weights applies to every dominated report. -/
theorem control
    (hcost : ∀ k, ∃ D ≥ (0:ℝ), ∀ x, c x * (∑ n ∈ Finset.range (depth Λ x), |w₀ k n|^k) ≤ D)
    (hc : ∀ x, 0 < c x) (hreport : Reports l a (reports Λ Z₀ z') w)
    (hw : ∀ k, ∃ C ≥ (0:ℝ), ∀ n, |w k n| ≤ C * |w₀ k n|) :
    ObservedTable.Control l a Z₀ Λ z' c := by
  refine ⟨w,hreport,depth Λ,depth_covers Λ,?_⟩
  intro k
  obtain ⟨D,hD,hbound⟩ := hcost k
  obtain ⟨C,hC,hcomparison⟩ := hw k
  refine ⟨C^k*D,mul_nonneg (pow_nonneg hC _) hD,fun x => ?_⟩
  calc
    _ ≤ c x * (∑ n ∈ Finset.range (depth Λ x), C^k * |w₀ k n|^k) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcomparison n) k) (hc x).le
    _ = C^k * (c x * (∑ n ∈ Finset.range (depth Λ x), |w₀ k n|^k)) := by
      rw [← Finset.mul_sum,mul_left_comm]
    _ ≤ C^k * D := mul_le_mul_of_nonneg_left (hbound x) (pow_nonneg hC _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Cost
end
