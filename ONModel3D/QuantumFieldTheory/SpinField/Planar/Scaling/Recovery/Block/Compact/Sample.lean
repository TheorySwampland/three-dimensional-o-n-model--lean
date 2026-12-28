module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Average
public import Mathlib.Tactic.Linarith

/-!
# Approximating a bounded wall integral by finitely many samples

Choose each additional sample so the square error of the unnormalized
sum increases by at most the uniform second-moment bound. Thus the
sample size is independent of the geometry and the state.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} {c : ℝ}

theorem step_square [IsProbabilityMeasure ν] {f : Y → ℝ} (hf : Continuous f)
    (hb : ∀ y, |f y| ≤ c) (r : ℝ) :
    (∫ y, (r + f y - ∫ z, f z ∂ν)^2 ∂ν) ≤ r^2 + c^2 := by
  let u := ∫ z, f z ∂ν
  have hs (y) : (r + f y - u)^2 ≤ ((r-u)^2 + c^2) + 2*(r-u) * f y := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
    rw [sq_abs] at h
    linarith only [h]
  have hi := compact_integrable (μ := ν) hf
  refine (integral_mono (compact_integrable (((continuous_const.add hf).sub continuous_const).pow 2))
    ((integrable_const _).add (hi.const_mul _)) hs).trans ?_
  rw [integral_add' (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul]
  change (r-u)^2+c^2+2*(r-u)*u ≤ _
  linarith only [sq_nonneg u]

variable [T2Space X] [SecondCountableTopology X] [SecondCountableTopology Y]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X × Y → ℝ}

theorem choose_sample (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (hf : Continuous f) (hb : ∀ q, |f q| ≤ c) {r : X → ℝ} (hr : Continuous r) :
    ∃ z, (∫ x, (r x + f (x,z) - ∫ y, f (x,y) ∂ν)^2 ∂μ) ≤
      (∫ x, (r x)^2 ∂μ) + c^2 := by
  let d x y := (r x + f (x,y) - ∫ t, f (x,t) ∂ν)^2
  have hc : Continuous (Function.uncurry d) :=
    (((hr.comp continuous_fst).add hf).sub
      ((continuous_mean (ν := ν) hf).comp continuous_fst)).pow 2
  have hi := compact_integrable (μ := μ.prod ν) hc
  obtain ⟨z,hz⟩ := exists_le_integral hi.integral_prod_right
  refine ⟨z,hz.trans ?_⟩
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  have h (x) : (∫ y, d x y ∂ν) ≤ r x ^ 2 + c^2 :=
    step_square (hf.comp (continuous_const.prodMk continuous_id)) (fun y => hb (x,y)) _
  have hj := compact_integrable (μ := μ) (hr.pow 2)
  refine (integral_mono hi.integral_prod_left (hj.add (integrable_const _)) h).trans_eq ?_
  rw [integral_add' hj (integrable_const _),integral_const,probReal_univ,one_smul]
  rfl

theorem samples (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (hf : Continuous f) (hb : ∀ q, |f q| ≤ c) (n : ℕ) :
    ∃ u : Fin n → Y, (∫ x, ((∑ i, f (x,u i)) - n * ∫ y, f (x,y) ∂ν)^2 ∂μ) ≤ n * c^2 := by
  induction n with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    let r x := (∑ i, f (x,u i)) - n * ∫ y, f (x,y) ∂ν
    have hr : Continuous r :=
      (continuous_finsetSum _ fun i _ => hf.comp (continuous_id.prodMk continuous_const)).sub
        ((continuous_mean hf).const_mul _)
    obtain ⟨z,hz⟩ := choose_sample μ ν hf hb hr
    refine ⟨Fin.cons z u,?_⟩
    have he (x) : (∑ i, f (x,(Fin.cons z u : Fin (n+1) → Y) i)) - ((n+1 : ℕ):ℝ) * (∫ y, f (x,y) ∂ν) =
        r x + f (x,z) - ∫ y, f (x,y) ∂ν := by
      rw [Fin.sum_univ_succ,Fin.cons_zero,Nat.cast_add,Nat.cast_one]
      simp only [Fin.cons_succ,r]
      ring
    simp_rw [he]
    refine hz.trans ((add_le_add_left hu _).trans_eq ?_)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
