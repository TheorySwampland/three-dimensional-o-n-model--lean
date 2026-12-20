module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Distribution
public import NonzeroQFT.JointMeasure

/-! A common family of Radon measures, indexed by the arity and its
actual labels. The representation holds on all compact tests, including
those meeting the coincidence locus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (RepresentsJointMeasure)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {n : ℕ}

namespace JointConvergence

theorem re_nonneg (h : JointConvergence ν a M L) (hp : HasPositiveSpinMoments ν)
    (l : Fin n → Fin N) (f : Test 2 n) (hf : ∀ x, 0 ≤ (f x).re) : 0 ≤ (M n l f).re := by
  have := h.neBot
  apply ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (h.tendsto n l f))
  intro p
  simp only [Function.comp_apply,jointSum_apply,Complex.re_sum,Complex.re_ofReal_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hp.jointWeight_nonneg _ _ _) (hf _)

theorem im_eq_zero_of_real (h : JointConvergence ν a M L)
    (l : Fin n → Fin N) (f : Test 2 n) (hf : ∀ x, (f x).im = 0) : (M n l f).im = 0 := by
  have := h.neBot
  refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (h.tendsto n l f))
    (tendsto_const_nhds.congr fun p => ?_)
  simp only [Function.comp_apply,jointSum_apply,Complex.im_sum,Complex.im_ofReal_mul,hf,
    mul_zero,Finset.sum_const_zero]

theorem exists_wordMeasure (h : JointConvergence ν a M L) (hp : HasPositiveSpinMoments ν)
    (n : ℕ) (l : Fin n → Fin N) :
    ∃ ρ : Measure (Config 2 n), ρ.Regular ∧ ∀ f : Test 2 n, HasCompactSupport ⇑f →
      Integrable ⇑f ρ ∧ M n l f = ∫ x, f x ∂ρ := by
  let embed : SchwartzMap (Config 2 n) ℝ →L[ℝ] Test 2 n :=
    SchwartzMap.postcompCLM Complex.ofRealCLM
  let A := Complex.reCLM.comp (((M n l).restrictScalars ℝ).comp embed)
  have hA (f : SchwartzMap (Config 2 n) ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ A f :=
    h.re_nonneg hp l (embed f) hf
  obtain ⟨ρ,hρ,hr⟩ := NonzeroQFT.exists_regularMeasure_of_nonneg_schwartz A.toLinearMap hA
  let : ρ.Regular := hρ
  have he (f : SchwartzMap (Config 2 n) ℝ) (hf : HasCompactSupport ⇑f) :
      M n l (embed f) = (∫ x, f x ∂ρ : ℝ) := by
    exact Complex.ext (hr f hf).2 (h.im_eq_zero_of_real l (embed f) (fun _ => rfl))
  refine ⟨ρ,hρ,fun F hF => ?_⟩
  have hi := F.continuous.integrable_of_hasCompactSupport hF (μ := ρ)
  let u := F.postcompCLM Complex.reCLM
  let v := F.postcompCLM Complex.imCLM
  have huv : F = embed u + Complex.I • embed v := by
    ext x
    exact (Complex.re_add_im (F x)).symm.trans (by simp [embed,u,v,mul_comm])
  refine ⟨hi,?_⟩
  calc
    M n l F = M n l (embed u) + Complex.I * M n l (embed v) := by
      conv_lhs => rw [huv,map_add,map_smul]
      rfl
    _ = (∫ x, (F x).re ∂ρ : ℝ) + Complex.I * (∫ x, (F x).im ∂ρ : ℝ) := by
      rw [he u (hF.comp_left (g := Complex.re) rfl),he v (hF.comp_left (g := Complex.im) rfl)]
      rfl
    _ = _ := by rw [mul_comm Complex.I]; exact integral_re_add_im hi

/-- The measure of one labelled word does not depend on which labels
are chosen at any other arity. -/
theorem exists_jointMeasure (h : JointConvergence ν a M L) (hp : HasPositiveSpinMoments ν) :
    ∃ ρ : ∀ n, (Fin n → Fin N) → Measure (Config 2 n),
      ∀ l : ∀ n, Fin n → Fin N, ∀ n,
        RepresentsJointMeasure (fun m => M m (l m)) n (ρ n (l n)) := by
  choose ρ hρ using h.exists_wordMeasure hp
  exact ⟨ρ,fun l n => hρ n (l n)⟩

end JointConvergence
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
