module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Tube
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Definition

/-! First order factors with complex coefficients on a finite ferromagnetic graph, item 8 of
decay-vanish.md, section four. The product of the factors `y + a z` and `y + a conj z` with
`0 ≤ y` and `0 ≤ re a` has a mean, and one more label has a mean, whose quotient lies in the
closed right half plane. The inequality is closed, so the null directions of the labels are limits
of directions in the open cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory MvPolynomial Metric
open StatisticalMechanics.LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped Topology ComplexConjugate

variable {I : Type*} [Fintype I] {N : ℕ+} {a i j : Fin N} {x v e : Axis I N → ℝ}
  {P : ℕ → MvPolynomial (Axis I N) ℝ} {W : (I → Spin N) → ℂ} {H : (I → Spin N) → ℝ} {M : ℝ}
  {l : List (ℝ × ℂ × (Axis I N → ℝ))}

/-- The product of the first order factors. -/
def slopes (a : Fin N) (l : List (ℝ × ℂ × (Axis I N → ℝ))) (σ : I → Spin N) : ℂ :=
  (l.map fun p => (p.1:ℂ) + p.2.1 * signal a p.2.2 σ).prod

theorem continuous_slopes (a : Fin N) (l : List (ℝ × ℂ × (Axis I N → ℝ))) :
    Continuous (slopes a l) :=
  continuous_list_prod _ fun p _ =>
    continuous_const.add (continuous_const.mul (continuous_signal a p.2.2))

/-- The approximants read the first order factors. -/
theorem reads_act (h : Reads a x P W M) (hv : v none = 0) (hl : ∀ p ∈ l, p.2.2 none = 0) (t : ℂ) :
    Tendsto (fun m => act (along (fun k => (x k : ℂ)) v t) l (P m)) atTop
      (𝓝 (∫ σ, Complex.exp (t * signal a v σ) * (slopes a l σ * W σ) ∂prior I N)) := by
  induction l generalizing P W M with
  | nil =>
    simpa [slopes,act] using (h.uniform hv (norm_nonneg t)).tendsto_at (x := t) (by simp)
  | cons p l ih =>
    have hl' : ∀ q ∈ l, q.2.2 none = 0 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have h1 := (ih h hl').const_mul (p.1:ℂ)
    have h2 := (ih (h.differentiate (hl p List.mem_cons_self)) hl').const_mul p.2.1
    have hW := h.1
    have c1 := continuous_signal a v
    have c2 := continuous_signal a p.2.2
    have c3 := continuous_slopes a l
    have hi (V : (I → Spin N) → ℂ) (hV : Continuous V) : Integrable V (prior I N) :=
      hV.integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (h1.add h2).congr' (.of_forall fun m => rfl) |>.trans_eq ?_
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
    congr 1
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [slopes,List.map_cons,List.prod_cons]
    ring

/-- The inequality for directions in the open cone. -/
theorem slopes_strict (h : Admits a H) {f : Axis I N → ℝ} (hf : f ∈ future I a)
    (he : e ∈ future I a) (hl : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2.1.im ∧ p.2.2 ∈ future I a)
    {t : ℝ} (ht : 0 < t) :
    ((∫ σ, Complex.exp (t * Complex.I * signal a f σ) * (slopes a l σ *
        (signal a e σ * (Real.exp (H σ) : ℂ))) ∂prior I N) *
      conj (∫ σ, Complex.exp (t * Complex.I * signal a f σ) * (slopes a l σ *
        (Real.exp (H σ) : ℂ)) ∂prior I N)).im ≤ 0 := by
  obtain ⟨_,x,P,M,r,_,hp,hr⟩ := h
  have hl' : ∀ p ∈ l, p.2.2 none = 0 := fun p hp => (hl p hp).2.2.1
  have h1 := reads_act hr hf.1 hl' (t * Complex.I)
  have h2 := reads_act (hr.differentiate he.1) hf.1 hl' (t * Complex.I)
  have h3 := Complex.continuous_im.continuousAt.tendsto.comp
    (h2.mul (Complex.continuous_conj.continuousAt.tendsto.comp h1))
  have h4 := le_of_tendsto h3 (b := 0) (by
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact act_im (hp m hm).1 (hp m hm).2 hl (future_smul hf ht) (fun k => by simp [along]) he)
  have h5 (V : (I → Spin N) → ℂ) : (∫ σ, V σ * (Real.exp (H σ + r) : ℂ) ∂prior I N) =
      (Real.exp r : ℂ) * ∫ σ, V σ * (Real.exp (H σ) : ℂ) ∂prior I N := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Real.exp_add,Complex.ofReal_mul]
    ring
  simp only [← mul_assoc] at h4 ⊢
  rw [h5,h5,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,
    Complex.im_ofReal_mul] at h4
  exact nonpos_of_mul_nonpos_right h4 (mul_pos (Real.exp_pos r) (Real.exp_pos r))

/-- The inequality for directions in the closed cone. -/
theorem slopes_causal (h : Admits a H) (he : e ∈ causal I a)
    (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2.1.im ∧ p.2.2 ∈ causal I a) :
    ((∫ σ, slopes a l σ * (signal a e σ * (Real.exp (H σ) : ℂ)) ∂prior I N) *
      conj (∫ σ, slopes a l σ * (Real.exp (H σ) : ℂ) ∂prior I N)).im ≤ 0 := by
  let u := beam (fun _ : I => 1) a
  have hu : u ∈ future I a := future_beam a fun _ => one_pos
  let k (ε : ℝ) : List (ℝ × ℂ × (Axis I N → ℝ)) :=
    l.map fun p => (p.1 + ε,p.2.1 + ε * Complex.I,p.2.2 + ε • u)
  have hs (ε : ℝ) (σ : I → Spin N) : slopes a (k ε) σ = (l.map fun p =>
      ((p.1:ℂ) + ε) + (p.2.1 + ε * Complex.I) * (signal a p.2.2 σ + ε * signal a u σ)).prod := by
    simp only [slopes,k,List.map_map,Function.comp_def,signal_add,signal_smul,Complex.ofReal_add]
  have hH : Continuous H := h.1
  have cs (e : Axis I N → ℝ) := continuous_signal a e
  have c1 : Continuous fun q : ℝ × (I → Spin N) => slopes a (k q.1) q.2 := by
    simp only [hs]
    refine continuous_list_prod _ fun p _ => ?_
    have := cs p.2.2
    have := cs u
    fun_prop
  have hc (V : ℝ × (I → Spin N) → ℂ) (hV : Continuous V) :
      Continuous fun ε : ℝ => ∫ σ, V (ε,σ) ∂prior I N := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := prior I N)
        (f := fun ε σ => V (ε,σ)) hV isCompact_univ
  have c2 := hc (fun q => Complex.exp (q.1 * Complex.I * signal a u q.2) * (slopes a (k q.1) q.2 *
      ((signal a e q.2 + q.1 * signal a u q.2) * (Real.exp (H q.2) : ℂ)))) (by
    have := cs u
    have := cs e
    fun_prop)
  have c3 := hc (fun q => Complex.exp (q.1 * Complex.I * signal a u q.2) * (slopes a (k q.1) q.2 *
      (Real.exp (H q.2) : ℂ))) (by
    have := cs u
    fun_prop)
  have h1 := le_of_tendsto (f := fun ε : ℝ => _) (((Complex.continuous_im.comp
    (c2.mul (Complex.continuous_conj.comp c3))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) (b := 0) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have h2 := slopes_strict h hu (causal_add_future he (future_smul hu hε')) (l := k ε)
      (fun p hp => by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        obtain ⟨h3,h4,h5⟩ := hl q hq
        exact ⟨by dsimp only; linarith,by simp; linarith,
          causal_add_future h5 (future_smul hu hε')⟩) hε'
    simp only [signal_add,signal_smul] at h2
    exact h2)
  have h0 (σ : I → Spin N) : slopes a (k 0) σ = slopes a l σ := by
    rw [hs,slopes]
    simp
  simpa [h0] using h1

/-- The product of the factors `y + a z` or `y + a conj z` at the points of a list. -/
def factors {X : Type*} (i j : Fin N) (K : List (ℝ × ℂ × Bool × X)) (σ : X → Spin N) : ℂ :=
  (K.map fun p => (p.1:ℂ) + p.2.1 * signed p.2.2.1 (coord i j (σ p.2.2.2))).prod

/-- One more label against the product of the factors on a finite graph. -/
theorem factors_graph [DecidableEq I] (h : Admits i H) (hij : i ≠ j)
    {K : List (ℝ × ℂ × Bool × I)} (hK : ∀ p ∈ K, 0 ≤ p.1 ∧ 0 ≤ p.2.1.re) (s : Bool) (x : I) :
    0 ≤ ((∫ σ, factors i j K σ * (signed s (coord i j (σ x)) * (Real.exp (H σ) : ℂ)) ∂prior I N) *
      conj (∫ σ, factors i j K σ * (Real.exp (H σ) : ℂ) ∂prior I N)).re := by
  let e (s : Bool) (x : I) : Axis I N → ℝ := Product.ray i j (if s then 1 else -1) (Pi.single x 1)
  have he (s : Bool) (x : I) : e s x ∈ causal I i :=
    Product.ray_causal hij (Pi.single_nonneg.mpr zero_le_one) (by cases s <;> simp)
  have hv (x : I) (σ : I → Spin N) : Product.value i j (Pi.single x 1) σ = coord i j (σ x) := by
    rw [Product.value,Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun y _ hy => by
      rw [Pi.single_eq_of_ne hy,Complex.ofReal_zero,zero_mul]]
    simp
  have hs (s : Bool) (x : I) (σ : I → Spin N) :
      signal i (e s x) σ = -Complex.I * signed s (coord i j (σ x)) := by
    cases s
    · simp only [e,signed,Bool.false_eq_true,ite_false,Product.signal_minus hij,hv]
    · simp only [e,signed,ite_true,Product.signal_plus hij,hv]
  let l := K.map fun p => (p.1,Complex.I * p.2.1,e p.2.2.1 p.2.2.2)
  have hl (σ : I → Spin N) : slopes i l σ = factors i j K σ := by
    simp only [slopes,l,factors,List.map_map,Function.comp_def,hs]
    congr 2
    funext p
    linear_combination (-p.2.1 * signed p.2.2.1 (coord i j (σ p.2.2.2))) * Complex.I_sq
  have h1 := slopes_causal h (he s x) (l := l) (fun p hp => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨(hK q hq).1,by simpa using (hK q hq).2,he _ _⟩)
  simp only [hl,hs] at h1
  have h2 (σ : I → Spin N) : factors i j K σ * (-Complex.I * signed s (coord i j (σ x)) *
      (Real.exp (H σ) : ℂ)) = -Complex.I * (factors i j K σ * (signed s (coord i j (σ x)) *
        (Real.exp (H σ) : ℂ))) := by ring
  simp only [h2] at h1
  rw [integral_const_mul,mul_assoc] at h1
  simp only [neg_mul,Complex.neg_im,Complex.I_mul_im,Left.neg_nonpos_iff] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
