module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Slice

/-! Polynomial approximation of the unnormalized imbalance as a function
of a single four-axis radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Set Split MeasureTheory
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {d : V → ℝ}

def sectionMass (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) (K : ℕ)
    (q : V → I) :=
  trunc u v J s (x d q) i K * trunc u v J 0 (d-x d q) i K

variable (h : Network u v J D) (s : E → ℝ)
include h

theorem continuous_sectionMass (d : V → ℝ) (i : V) (K : ℕ) :
    Continuous (sectionMass u v J s d i K) :=
  ((continuous_trunc h s i K).comp (x_cont d)).mul
    ((continuous_trunc h 0 i K).comp (continuous_const.sub (x_cont d)))

theorem section_error (hd : d ∈ Icc 0 1) (i : V) (K : ℕ)
    {f : (V → I) → ℝ} (hc : Continuous f) (hf : ∀ q, |f q| ≤ 1) :
    |(∫ q, plus u v J s d (x d q) * f q) - (∫ q, sectionMass u v J s d i K q * f q)| ≤
      tailMass u v J s d i K + decay D K * mass d (plus u v J s d) := by
  have hp := (plus_weight u v h.strength s d).cont.comp (x_cont d)
  have ht := (Angular.continuous_tail h s i K).comp (x_cont d)
  have hi : Integrable (fun q => plus u v J s d (x d q) * f q) volume :=
    (hp.mul hc).integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hj : Integrable (fun q => sectionMass u v J s d i K q * f q) volume :=
    ((continuous_sectionMass h s d i K).mul hc).integrable_of_hasCompactSupport
      (μ := volume) (.of_compactSpace _)
  have hu : Integrable (fun q => plus u v J s d (x d q) * Angular.tail u v J s (x d q) i K) volume :=
    (hp.mul ht).integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hv : Integrable (fun q => decay D K * plus u v J s d (x d q)) volume :=
    (hp.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)).const_mul
      (decay D K)
  rw [← integral_sub hi hj, tailMass, mass, ← integral_const_mul, ← integral_add hu hv,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hu.add hv) (.of_forall fun q => ?_)
  obtain ⟨hx, hy⟩ := share_mem hd q
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, plus_eq]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf q)).trans (product_cost h s hx hy i K)

theorem imbalance_signal (hd : Box d) (i : V) (K : ℕ) :
    Signal K (fun z => imbalance u v J s (Function.update d i z) i)
      (fun z => tailMass u v J s (Function.update d i z) i K +
        decay D K * mass (Function.update d i z) (plus u v J s (Function.update d i z))) := by
  have hc := continuous_line d i
  refine ⟨(continuous_imbalance u v J s i).comp hc,
    ((continuous_tailMass h s i K).comp hc).add
      (continuous_const.mul ((continuous_mass u v J s).comp hc)),
    imbalance_line_nonneg u v h.strength s hd i, ?_⟩
  let f (q : V → I) := 2*(q i).val - 1
  let a (q : V → I) (n : ℕ) := Angular.coeff u v J s (x d q) i n * (q i).val ^ n
  let b (q : V → I) (n : ℕ) := Angular.coeff u v J 0 (d-x d q) i n * (1-(q i).val) ^ n
  have hf : Continuous f := by unfold f; fun_prop
  have ha (n) : Continuous fun q => a q n :=
    ((Angular.continuous_coeff h s i n).comp (x_cont d)).mul (by fun_prop)
  have hb (n) : Continuous fun q => b q n :=
    ((Angular.continuous_coeff h 0 i n).comp (continuous_const.sub (x_cont d))).mul (by fun_prop)
  obtain ⟨P, hP, he⟩ := integrated_product (μ := volume) ha hb hf K
  refine ⟨P, hP, fun z hz => ?_⟩
  have hq (q : V → I) : sectionMass u v J s (Function.update d i z) i K q =
      Slope.low (a q) K z * Slope.low (b q) K z := by
    obtain ⟨h₁,h₂⟩ := share_update d q i z
    rw [sectionMass, h₂, h₁, trunc_update, trunc_update]
  have hf' (q) : |f q| ≤ 1 := by
    unfold f
    exact abs_le.mpr ⟨by linarith only [(q i).property.1], by linarith only [(q i).property.2]⟩
  have ht := section_error h s (Angular.update_mem (box_mem hd) i hz) i K hf hf'
  simp only [hq, ← he] at ht
  exact ht

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
