module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Size
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Extend

/-! Two samples which are conditionally independent and equally distributed given
a point of a further probability space: regularity in the point and the moments of
lower order, non-gaussianity/positive/polynomial.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory ProbabilityTheory

variable {P S α β : Type} [MeasurableSpace P] [MeasurableSpace S] [Fintype α] [Fintype β]

/-- The data of one side: a vector, a second vector and a scalar, all bounded. -/
structure Data (P S α β : Type) [MeasurableSpace P] [MeasurableSpace S] where
  U : P → S → α → ℝ
  F : P → S → β → ℝ
  H : P → S → ℝ
  hU : ∀ a, Bounded fun x : P × S => U x.1 x.2 a
  hF : ∀ k, Bounded fun x : P × S => F x.1 x.2 k
  hH : Bounded fun x : P × S => H x.1 x.2

namespace Data

variable (X : Data P S α β) (κ : Kernel P S) [IsMarkovKernel κ]

omit [Fintype α] [Fintype β] in
theorem sliceU (p : P) (a : α) : Bounded fun s => X.U p s a := (X.hU a).comp measurable_prodMk_left

omit [Fintype α] [Fintype β] in
theorem sliceF (p : P) (k : β) : Bounded fun s => X.F p s k := (X.hF k).comp measurable_prodMk_left

omit [Fintype α] [Fintype β] in
theorem sliceH (p : P) : Bounded (X.H p) := X.hH.comp measurable_prodMk_left

/-- The conditional mean over both samples. -/
theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bounded.double {f : P × (S × S) → ℝ}
    (hf : Bounded f) : Bounded fun p => ∫ z, f (p, z) ∂(κ p).prod (κ p) := by
  simpa only [Kernel.prod_apply] using hf.kernel (κ ×ₖ κ)

omit [Fintype α] [Fintype β] in
theorem dev_joint (a : α) : Bounded fun x : P × S => dev (κ x.1) (X.U x.1) x.2 a :=
  (X.hU a).sub (((X.hU a).kernel κ).comp measurable_fst)

omit [Fintype β] in
theorem side_joint : Bounded fun x : P × S => side (κ x.1) (X.U x.1) (X.H x.1) x.2 :=
  (Bounded.sum _ fun a => (((X.hU a).kernel κ).comp measurable_fst).mul (X.dev_joint κ a)).add
    (X.hH.sub ((X.hH.kernel κ).comp measurable_fst))

omit [Fintype β] in
theorem overlap_joint : Bounded fun x : P × (S × S) => overlap (X.U x.1) (X.H x.1) x.2 := by
  have h1 : Measurable fun x : P × (S × S) => (x.1, x.2.1) := by fun_prop
  have h2 : Measurable fun x : P × (S × S) => (x.1, x.2.2) := by fun_prop
  exact ((Bounded.sum _ fun a => ((X.hU a).comp h1).mul ((X.hU a).comp h2)).add
    (X.hH.comp h1)).add (X.hH.comp h2)

omit [Fintype α] in
theorem pair_joint : Bounded fun x : P × (S × S) => pair (X.F x.1) x.2 := by
  have h1 : Measurable fun x : P × (S × S) => (x.1, x.2.1) := by fun_prop
  have h2 : Measurable fun x : P × (S × S) => (x.1, x.2.2) := by fun_prop
  exact Bounded.sum _ fun k => ((X.hF k).comp h1).mul ((X.hF k).comp h2)

omit [Fintype β] in
theorem center_joint : Bounded fun p => center (κ p) (X.U p) (X.H p) := by
  have := X.overlap_joint.double κ
  refine (congrArg Bounded (funext fun p => ?_)).mp this
  exact integral_overlap (κ p) (X.sliceU p) (X.sliceH p)

theorem tensor_joint {g : P → S → ℝ} (hg : Bounded fun x : P × S => g x.1 x.2) (c : ℕ) :
    Bounded fun p => tensor (κ p) (X.U p) (X.F p) (g p) c :=
  Bounded.sum _ fun v => Bounded.sum _ fun k => (((Bounded.prod _ fun i =>
    X.dev_joint κ (v i)).mul (X.hF k)).mul hg |>.kernel κ).pow 2

/-- The square of the Hilbert--Schmidt norm of the conditional mean of
`Z ⊗ ... ⊗ Z ⊗ F` with `Z = U - E[U]`. -/
def moment (c : ℕ) (p : P) : ℝ := tensor (κ p) (X.U p) (X.F p) (fun _ => 1) c

theorem moment_bounded (c : ℕ) : Bounded (X.moment κ c) := X.tensor_joint κ (.const 1) c

end Data

/-- Moments of lower order from one high moment. -/
theorem pow_le_of_pow {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) {q n : ℕ} (h : q ≤ n) :
    x ^ q ≤ a ^ q * (1 + (x / a) ^ n) := by
  have hy : 0 ≤ x / a := by positivity
  have e : x ^ q = a ^ q * (x / a) ^ q := by rw [← mul_pow]; field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (x / a) 1 with c | c
  · exact (pow_le_one₀ hy c).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ c h).trans (le_add_of_nonneg_left zero_le_one)

/-- The integrated form for a bounded function of the point and a sample. -/
theorem integral_pow_le_of_pow (π : Measure P) [IsProbabilityMeasure π] (κ : Kernel P S)
    [IsMarkovKernel κ] {f : P × S → ℝ} (hf : Bounded f) (h0 : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a)
    {q n : ℕ} (h : q ≤ n) (hn : ∫ p, ∫ s, f (p, s) ^ n ∂κ p ∂π ≤ a ^ n) :
    ∫ p, ∫ s, f (p, s) ^ q ∂κ p ∂π ≤ 2 * a ^ q := by
  have sl (p : P) : Bounded fun s => f (p, s) := hf.comp measurable_prodMk_left
  have step (p : P) : ∫ s, f (p, s) ^ q ∂κ p ≤
      a ^ q * (1 + (a ^ n)⁻¹ * ∫ s, f (p, s) ^ n ∂κ p) := by
    have b := ((sl p).pow n).const_mul (a ^ n)⁻¹
    refine (integral_mono (((sl p).pow q).integrable _)
      ((((Bounded.const 1).add b).const_mul (a ^ q)).integrable _) fun s => ?_).trans (le_of_eq ?_)
    · refine (pow_le_of_pow (h0 (p, s)) ha h).trans (le_of_eq ?_)
      rw [div_pow]; ring
    · rw [integral_const_mul, integral_add (integrable_const _) (b.integrable _),
        integral_const_mul]
      simp
  have k (r : ℕ) : Bounded fun p => ∫ s, f (p, s) ^ r ∂κ p := (hf.pow r).kernel κ
  refine (integral_mono ((k q).integrable _) ((((Bounded.const 1).add ((k n).const_mul
    (a ^ n)⁻¹)).const_mul (a ^ q)).integrable _) step).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) (((k n).const_mul _).integrable _),
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have : (a ^ n)⁻¹ * ∫ p, ∫ s, f (p, s) ^ n ∂κ p ∂π ≤ 1 :=
    (mul_le_mul_of_nonneg_left hn (by positivity)).trans (le_of_eq (by field_simp))
  nlinarith [pow_pos ha q]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
