module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Compare
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The bounds of the labels by the response to one source, plateau/row.md (1). The
logarithmic derivative in one positive source decreases in every other one, and
at zero positive source the planar charge leaves a single table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open StatisticalMechanics.LeeYang (prior partition hasSum_exp_integral)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels continuous_value continuous_labels table table_zero)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}
  {p q a b : I → ℝ} {P M : List (I → ℝ)}

/-- A ratio whose derivative has a fixed sign, without quotients. -/
theorem ratio_le {A B A' B' : ℝ → ℝ} (hA : ∀ s, HasDerivAt A (A' s) s)
    (hB : ∀ s, HasDerivAt B (B' s) s) (hp : ∀ s, 0 ≤ s → 0 < B s)
    (h : ∀ s, 0 ≤ s → A' s * B s ≤ A s * B' s) {s : ℝ} (hs : 0 ≤ s) : A s * B 0 ≤ A 0 * B s := by
  have hd (r : ℝ) (hr : 0 ≤ r) := (hA r).div (hB r) (hp r hr).ne'
  have hm : AntitoneOn (fun r => A r / B r) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt) (fun r hr => ?_) fun r hr => ?_
    · rw [interior_Ici] at hr
      exact (hd r (le_of_lt hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hr
      have hr' : 0 ≤ r := le_of_lt hr
      have hq := (hd r hr').deriv
      change deriv (fun r => A r / B r) r = _ at hq
      rw [hq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [h r hr']) (sq_nonneg _)
  have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  exact (div_le_div_iff₀ (hp s hs) (hp 0 le_rfl)).mp this

theorem labels_replicate (i j : Fin N) (P : Multiset (I → ℝ)) (q : I → ℝ) (n : ℕ)
    (σ : I → Spin N) : labels i j P (Multiset.replicate n q) σ =
      labels i j P 0 σ * conj (value i j q σ) ^ n := by
  simp [labels]

/-- Without the positive source only the balanced term remains. -/
theorem load_zero (hij : i ≠ j) (q : I → ℝ) (P : List (I → ℝ)) :
    load u v J i j 0 q P [] =
      table u v J i j P (Multiset.replicate P.length q) / P.length.factorial := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hZ := LeeYang.partition_pos hH
  have hW := continuous_weight hH (continuous_labels i j (P : Multiset (I → ℝ)) 0)
  have h := (Complex.reCLM.hasSum (hasSum_exp_integral (μ := prior I N) hW
    (Complex.continuous_conj.comp (continuous_value i j q)) 1)).mul_left
      (partition (exchange (N := N) u v J))⁻¹
  have ht (n : ℕ) : (partition (exchange (N := N) u v J))⁻¹ *
      Complex.reCLM (((1 ^ n / n.factorial : ℝ) : ℂ) * ∫ z, (conj (value i j q z)) ^ n *
        (labels i j (P : Multiset (I → ℝ)) 0 z * (Real.exp (exchange u v J z) : ℂ)) ∂prior I N) =
      table u v J i j P (Multiset.replicate n q) / n.factorial := by
    have hc := cmean_re hH (continuous_labels i j (P : Multiset (I → ℝ)) (Multiset.replicate n q))
    rw [table, ← hc, cmean, Complex.div_ofReal_re, Complex.reCLM_apply, Complex.re_ofReal_mul,
      one_pow]
    simp only [labels_replicate]
    rw [show (∫ z, (conj (value i j q z)) ^ n * (labels i j (P : Multiset (I → ℝ)) 0 z *
      (Real.exp (exchange u v J z) : ℂ)) ∂prior I N) = ∫ z, labels i j (P : Multiset (I → ℝ)) 0 z *
        conj (value i j q z) ^ n * (Real.exp (exchange u v J z) : ℂ) ∂prior I N from
      integral_congr_ae (.of_forall fun z => by ring)]
    ring
  simp only [Function.comp_def, ht] at h
  have hs := h.unique (hasSum_single P.length fun n hn => by
    rw [table_zero hij (by simpa using Ne.symm hn), zero_div])
  rw [← hs, load, cmean, Complex.div_ofReal_re, Complex.reCLM_apply, div_eq_inv_mul]
  congr 2
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [loaded, Complex.ofReal_one, one_mul, value, Pi.zero_apply, Complex.ofReal_zero,
    zero_mul, Finset.sum_const_zero, zero_add]
  rw [show (([] : List (I → ℝ)) : Multiset (I → ℝ)) = 0 from rfl]
  ring

theorem hasDerivAt_load' (u v : E → I) (J : E → ℝ) (i j : Fin N) (p q b : I → ℝ)
    (P M : List (I → ℝ)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => load u v J i j p (q + r • b) P M)
      (load u v J i j p (q + s • b) P (b :: M)) s := by
  simp only [load_symm u v J i j p]
  exact hasDerivAt_load u v J i j q p b M P s

omit [Fintype I] in
theorem add_smul_nonneg (hp : 0 ≤ p) (hb : 0 ≤ b) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ p + s • b :=
  add_nonneg hp (smul_nonneg hs hb)

variable [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)

include hij hJ

/-- The response to the positive source is largest when that source is absent. -/
theorem load_row (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) :
    load u v J i j p q [a] [] ≤ load u v J i j 0 q [a] [] * load u v J i j p q [] [] := by
  have h := ratio_le (hasDerivAt_load u v J i j 0 q p [a] []) (hasDerivAt_load u v J i j 0 q p [] [])
    (fun s hs => one_pos.trans_le (one_le_load hij hJ (add_smul_nonneg le_rfl hp hs) hq))
    (fun s hs => load_rayleigh hij hJ _ q hp ha (by simp) (by simp)) zero_le_one
  have h0 : load u v J i j 0 q [] [] = 1 := by
    rw [load_zero hij]
    simp [table, labels, LayerBridge.Capacity.mean_const
      (continuous_exchange (u := u) (v := v) (J := J) N)]
  simpa [h0] using h

/-- The growth of the partition function along one positive source. -/
theorem load_growth (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    load u v J i j (p + r • b) q [] [] ≤
      load u v J i j p q [] [] * Real.exp (r * load u v J i j 0 q [b] []) := by
  have he (s : ℝ) : HasDerivAt (fun s => Real.exp (s * load u v J i j 0 q [b] []))
      (Real.exp (s * load u v J i j 0 q [b] []) * load u v J i j 0 q [b] []) s := by
    simpa using ((hasDerivAt_id s).mul_const (load u v J i j 0 q [b] [])).exp
  have h := ratio_le (hasDerivAt_load u v J i j p q b [] []) he (fun s _ => Real.exp_pos _)
    (fun s hs => ?_) hr
  · simpa using h
  · have := load_row (u := u) (v := v) hij hJ (add_smul_nonneg hp hb hs) hq hb
    nlinarith [Real.exp_pos (s * load u v J i j 0 q [b] [])]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
