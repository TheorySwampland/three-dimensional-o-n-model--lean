module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Shift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Shear

/-! Stability of the source function of a stable interaction after finitely many inserted
signals and first order factors, continuity/cone-source.md and reconnect/exchange.md. The
source moves along a causal direction from an arbitrary real base point, and one further
causal insertion has a complex coefficient in the upper half plane or zero. The function
has no zero in the upper half plane, unless it vanishes identically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open Filter MeasureTheory Metric
open scoped Topology
open StatisticalMechanics.LeeYang
open Product (slopes continuous_slopes reads_shears stable_shears shears)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (StableAt tags continuous_tags
  reads_tags applyList)

variable {I : Type*} [Fintype I] {N : ℕ+} {i : Fin N} {v w e : Axis I N → ℝ}
  {l : List (ℝ × (Axis I N → ℝ))} {k : List (Axis I N → ℝ)} {H : (I → Spin N) → ℝ} {y s t : ℂ}

/-- The insertions and the real base point. -/
def weight (i : Fin N) (l : List (ℝ × (Axis I N → ℝ))) (k : List (Axis I N → ℝ))
    (v : Axis I N → ℝ) (σ : I → Spin N) : ℂ :=
  Complex.exp (signal i v σ) * (tags i k σ * slopes i l σ)

/-- The source function along the direction `e`. -/
def source (H : (I → Spin N) → ℝ) (i : Fin N) (l : List (ℝ × (Axis I N → ℝ)))
    (k : List (Axis I N → ℝ)) (v w : Axis I N → ℝ) (y : ℂ) (e : Axis I N → ℝ) (t : ℂ) : ℂ :=
  ∫ σ, Complex.exp (t * signal i e σ) *
    ((1 + y * signal i w σ) * (weight i l k v σ * (Real.exp (H σ) : ℂ))) ∂prior I N

theorem continuous_weight (i : Fin N) (l : List (ℝ × (Axis I N → ℝ))) (k : List (Axis I N → ℝ))
    (v : Axis I N → ℝ) : Continuous (weight i l k v) :=
  (continuous_signal i v).cexp.mul ((continuous_tags i k).mul (continuous_slopes i l))

/-- A stable polynomial plus a multiple of a derivative has no zero in the tube. -/
theorem tube_ne_zero {Q : MvPolynomial (Axis I N) ℝ} {d : ℕ} (h : StableAt i d Q)
    (hw : w ∈ future I i) {z : Axis I N → ℂ} {f : Axis I N → ℝ} (hf : f ∈ future I i)
    (hz : ∀ a, (z a).im = f a) (hy : 0 < y.im ∨ y = 0) :
    complexEval z Q + y * complexEval z (dir w Q) ≠ 0 := by
  have h0 : complexEval z Q ≠ 0 := nonzero_tube h.1 (h.2 _ hf) z hz
  rcases hy with hy | rfl
  swap
  · simpa using h0
  have he : (complexLine Q z w).eval 0 = complexEval z Q := by
    rw [eval_complexLine]
    simp
  have hd : (complexLine Q z w).derivative.eval 0 = complexEval z (dir w Q) := by
    rw [derivative_complexLine, eval_complexLine]
    simp
  have hl := logDeriv_im_nonpos (complexLine Q z w) (fun s hs => by
    rw [eval_complexLine]
    exact nonzero_tube h.1 (h.2 _ (future_add hf (future_smul hw hs))) _
      fun a => by simp [hz a]) (he ▸ h0)
  rw [he, hd] at hl
  intro hs
  have hr : complexEval z (dir w Q) / complexEval z Q = -y⁻¹ := by
    have hy' : y ≠ 0 := fun h => by simp [h] at hy
    field_simp
    linear_combination hs
  rw [hr, Complex.neg_im, Complex.inv_im] at hl
  have hp : 0 < Complex.normSq y := Complex.normSq_pos.mpr fun h => by simp [h] at hy
  have := div_pos hy hp
  rw [neg_div] at hl
  linarith

/-- No zero in the upper half plane, for strictly causal directions. -/
theorem source_future (h : Admits i H) [Nonempty I] (hv : v none = 0) (hw : w ∈ future I i)
    (he : e ∈ future I i) (hl : ∀ p ∈ l, p.2 ∈ future I i) (hk : ∀ u ∈ k, u ∈ future I i)
    (hy : 0 < y.im ∨ y = 0) (hs : source H i l k v w y e s ≠ 0) (ht : 0 < t.im) :
    source H i l k v w y e t ≠ 0 := by
  obtain ⟨_, x, P, M, r, hx, hp, hr⟩ := h
  obtain ⟨_, h1⟩ := reads_shears hr hx fun p hp => (hl p hp).1
  obtain ⟨_, h2⟩ := reads_tags h1 fun u hu => (hk u hu).1
  have h3 := reads_shift h2 hv
  have h4 := h3.differentiate hw.1
  let W (σ : I → Spin N) := weight i l k v σ * (Real.exp (H σ + r) : ℂ)
  have hW : Continuous W := by
    have := h3.1
    refine this.congr fun σ => ?_
    simp only [W, weight]
    ring
  let F (m : ℕ) (t : ℂ) := complexEval (along (fun a => ((x + v) a : ℂ)) e t)
      (applyList k (shears l (P m))) +
    y * complexEval (along (fun a => ((x + v) a : ℂ)) e t) (dir w (applyList k (shears l (P m))))
  let f (t : ℂ) := ∫ σ, Complex.exp (t * signal i e σ) * ((1 + y * signal i w σ) * W σ) ∂prior I N
  have hf (t : ℂ) : f t = Real.exp r * source H i l k v w y e t := by
    rw [source, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [W, Real.exp_add, Complex.ofReal_mul]
    ring
  have hu (ρ : ℝ) (hρ : 0 ≤ ρ) : TendstoUniformlyOn F f atTop (closedBall 0 ρ) := by
    have ha := h3.uniform he.1 hρ
    have hb := (uniformContinuous_const_smul y).comp_tendstoUniformlyOn (h4.uniform he.1 hρ)
    refine (ha.add hb).congr_right fun t _ => ?_
    have hi (V : (I → Spin N) → ℂ) (hV : Continuous V) : Integrable V (prior I N) :=
      hV.integrable_of_hasCompactSupport (.of_compactSpace _)
    have c1 := h3.1
    have c2 := h4.1
    have c0 := continuous_signal i e
    simp only [Pi.add_apply, Function.comp_apply, smul_eq_mul]
    rw [← integral_const_mul, ← integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [W, weight]
    ring
  have hne : f t ≠ 0 := by
    refine limit_ne_zero (U := {t : ℂ | 0 < t.im}) (isOpen_lt continuous_const
      Complex.continuous_im) (fun m => ?_) hu ?_ (w := s) ?_ ht
    · exact (differentiable_along _ _ _).add ((differentiable_along _ _ _).const_mul y)
    · filter_upwards [eventually_gt_atTop 0, (tendsto_level I).eventually_ge_atTop (k.length + 1)]
        with m hm hd t ht
      have hq := ((stable_shears (hp m hm) (by omega) hl).walk he x hk (by omega)).1
      exact tube_ne_zero hq hw (future_smul he ht) (fun a => by simp [along]) hy
    · rw [hf]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne') hs
  rw [hf] at hne
  exact right_ne_zero_of_mul hne

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
