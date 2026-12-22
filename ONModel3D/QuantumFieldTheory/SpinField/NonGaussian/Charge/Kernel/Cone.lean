module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Angle
import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace

/-! A cone of folded observables. Multiplying by a cosine character in
the first family or by a coordinate in the second family preserves
nonnegativity against all the tests. Compactness allows the exponential
of the interaction to be handled by its Banach algebra power series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Fold

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {I : Type} [Fintype I] {f g : Angles I → ℝ}

structure Admissible (f : Angles I → ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ p m n, 0 ≤ ∫ z, test p m n z * f z ∂law I

theorem admissible_one : Admissible (fun _ : Angles I => 1) :=
  ⟨continuous_const,fun p m n => by simpa only [mul_one] using test_nonneg p m n⟩

theorem Admissible.integrable (hf : Admissible f) (p : XY.Charge I) (m n : I → ℕ) :
    Integrable (fun z => test p m n z * f z) (law I) :=
  ((continuous_test p m n).mul hf.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

def Positive (f : Angles I → ℝ) : Prop :=
  ∀ g : Angles I → ℝ, Admissible g → Admissible fun z => f z * g z

namespace Positive

theorem admissible (hf : Positive f) : Admissible f := by
  simpa only [mul_one] using hf _ admissible_one

theorem integral_nonneg (hf : Positive f) : 0 ≤ ∫ z, f z ∂law I := by
  simpa [test,monomial,powers,XY.re] using hf.admissible.nonneg 1 0 0

theorem const {c : ℝ} (hc : 0 ≤ c) : Positive (fun _ : Angles I => c) := by
  intro g hg
  refine ⟨continuous_const.mul hg.continuous,fun p m n => ?_⟩
  simp_rw [mul_left_comm _ c,integral_const_mul]
  exact mul_nonneg hc (hg.nonneg p m n)

theorem mul (hf : Positive f) (hg : Positive g) : Positive (fun z => f z * g z) := by
  intro r hr
  simpa only [mul_assoc] using hf _ (hg r hr)

theorem add (hf : Positive f) (hg : Positive g) : Positive (fun z => f z + g z) := by
  intro r hr
  have h := hf r hr
  have k := hg r hr
  simp only [add_mul]
  refine ⟨h.continuous.add k.continuous,fun p m n => ?_⟩
  simp only [mul_add]
  rw [integral_add (h.integrable p m n) (k.integrable p m n)]
  exact add_nonneg (h.nonneg p m n) (k.nonneg p m n)

theorem sum {J : Type} (s : Finset J) (u : J → Angles I → ℝ)
    (hu : ∀ j ∈ s, Positive (u j)) : Positive (fun z => ∑ j ∈ s, u j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (I := I) (le_refl (0 : ℝ)))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hu j (Finset.mem_insert_self _ _)).add (ih fun i hi =>
      hu i (Finset.mem_insert_of_mem hi))

theorem pow (hf : Positive f) (k : ℕ) : Positive (fun z => f z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (const (I := I) zero_le_one)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem character (q : XY.Charge I) : Positive (fun z : Angles I => XY.re (q z.1)) := by
  intro g hg
  have hc : Continuous (fun z : Angles I => XY.re (q z.1)) :=
    XY.continuous_re.comp ((map_continuous q).comp continuous_fst)
  refine ⟨hc.mul hg.continuous,fun p m n => ?_⟩
  have h := add_nonneg (hg.nonneg (p*q) m n) (hg.nonneg (p/q) m n)
  rw [← integral_add (hg.integrable (p*q) m n) (hg.integrable (p/q) m n)] at h
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 2 by norm_num)
  rw [← integral_const_mul]
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards with z
  change XY.re (p z.1 * q z.1) * monomial m n z.2 * g z +
    XY.re (p z.1 / q z.1) * monomial m n z.2 * g z =
    2 * (XY.re (p z.1) * monomial m n z.2 * (XY.re (q z.1) * g z))
  rw [XY.real_mul,XY.real_div]
  ring

theorem re (i : I) : Positive (fun z : Angles I => XY.re (z.2 i)) := by
  classical
  intro g hg
  have hc : Continuous (fun z : Angles I => XY.re (z.2 i)) :=
    XY.continuous_re.comp ((continuous_apply i).comp continuous_snd)
  refine ⟨hc.mul hg.continuous,fun p m n => ?_⟩
  refine (hg.nonneg p (Function.update m i (m i+1)) n).trans_eq (integral_congr_ae ?_)
  filter_upwards with z
  rw [test,test,monomial,monomial,powers_step,Function.comp_apply]
  ring

theorem im (i : I) : Positive (fun z : Angles I => XY.im (z.2 i)) := by
  classical
  intro g hg
  have hc : Continuous (fun z : Angles I => XY.im (z.2 i)) :=
    XY.continuous_im.comp ((continuous_apply i).comp continuous_snd)
  refine ⟨hc.mul hg.continuous,fun p m n => ?_⟩
  refine (hg.nonneg p m (Function.update n i (n i+1))).trans_eq (integral_congr_ae ?_)
  filter_upwards with z
  rw [test,test,monomial,monomial,powers_step,Function.comp_apply]
  ring

theorem integral_exp (hf : Positive f) (hg : Positive g) :
    0 ≤ ∫ z, f z * Real.exp (g z) ∂law I := by
  let F : C(Angles I,ℝ) := ⟨f,hf.admissible.continuous⟩
  let G : C(Angles I,ℝ) := ⟨g,hg.admissible.continuous⟩
  let L := ReflectionKernel.functional (law I) F (ContinuousMap.id (Angles I))
  have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) G)
  simp only [map_smul,smul_eq_mul] at hs
  have hn (j : ℕ) : 0 ≤ (j.factorial : ℝ)⁻¹ * L (G ^ j) := by
    refine mul_nonneg (by positivity) ?_
    change 0 ≤ ∫ z, f z * (G ^ j) z ∂law I
    simp only [ContinuousMap.pow_apply]
    exact (hf.mul (hg.pow j)).integral_nonneg
  have h := (hn 0).trans (le_hasSum hs 0 fun j _ => hn j)
  change 0 ≤ ∫ z, f z * NormedSpace.exp G z ∂law I at h
  simp only [Laplace.exp_apply] at h
  exact h

end Positive
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Fold
end
