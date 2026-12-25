module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Rayleigh

/-! The ratio of two consecutive insertions on the imaginary axis, plateau/score.md (4).
For every approximant the ratio is a sum of simple fractions with nonnegative
weights in the square of the imaginary part, whatever the signs of the roots. Every
linear inequality between values of such fractions passes to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory
open StatisticalMechanics.LeeYang (prior partition Admits Axis signal future causal along complexEval
  complex_line_eval causal_add_future future_smul continuous_signal beam
  future_beam tendsto_level line_ne_zero)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (StableAt tags continuous_tags
  reads_tags applyList adjust read nonreal imaginary)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (continuous_signal_adjust
  continuous_tags_adjust)
open MvPolynomial (affineLineRestriction)
open scoped Topology

variable {I ι : Type*} [Fintype I] [Fintype ι] {N : ℕ+} {i : Fin N} {e w : Axis I N → ℝ}
  {k : List (Axis I N → ℝ)} {H : (I → Spin N) → ℝ} {y l : ι → ℝ}

/-- The mean of inserted signals at the point `i y` of the line in the direction `e`. -/
def weigh (H : (I → Spin N) → ℝ) (i : Fin N) (e : Axis I N → ℝ) (k : List (Axis I N → ℝ)) (y : ℝ) :
    ℂ := cmean H fun σ => tags i k σ * Complex.exp (Complex.I * y * signal i e σ)

omit [Fintype I] in
theorem read_line (x e : Axis I N → ℝ) (Q : MvPolynomial (Axis I N) ℝ) (z : ℂ) :
    read (affineLineRestriction x e Q) z = complexEval (along (fun i => (x i : ℂ)) e z) Q := by
  have h := complex_line_eval Q x e z
  rw [Polynomial.eval_map] at h
  refine h.trans (congrArg (fun f => MvPolynomial.eval₂ Complex.ofRealHom f Q) (funext fun i => ?_))
  rw [along, mul_comm]

variable [Nonempty I]

theorem combine_future (h : Admits i H) (he : e ∈ future I i) (hw : w ∈ future I i)
    (hk : ∀ a ∈ k, a ∈ future I i) (hy : ∀ n, 0 < y n)
    (hl : ∀ c : ℝ, 0 ≤ c → 0 ≤ ∑ n, l n / (y n ^ 2 + c)) (h0 : ∀ n, weigh H i e k (y n) ≠ 0) :
    0 ≤ ∑ n, l n * (-(weigh H i e (w :: k) (y n) / weigh H i e k (y n)).im / y n) := by
  obtain ⟨hH, x, P, M, r, _, hs, hr⟩ := h
  let c : ℂ := (Real.exp r * partition H : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.exp_pos _) (LeeYang.partition_pos hH)).ne'
  have ht (j : List (Axis I N → ℝ)) (hj : ∀ a ∈ j, a ∈ future I i) (n : ι) :
      Tendsto (fun m => read (affineLineRestriction x e (applyList j (P m))) (Complex.I * y n)) atTop
        (𝓝 (c * weigh H i e j (y n))) := by
    obtain ⟨B, hB⟩ := reads_tags hr fun a ha => (hj a ha).1
    have hu := (hB.uniform he.1 (hy n).le).tendsto_at (x := Complex.I * y n) (by
      simp [abs_of_pos (hy n)])
    simp only [read_line]
    refine hu.trans (le_of_eq (congrArg 𝓝 ?_))
    rw [weigh, cmean, show c = (Real.exp r : ℂ) * (partition H : ℂ) by simp [c], mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos hH).ne'),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Real.exp_add, Complex.ofReal_mul]
    ring
  have hwk : ∀ a ∈ w :: k, a ∈ future I i := List.forall_mem_cons.mpr ⟨hw, hk⟩
  have hq (n : ι) : Tendsto (fun m => read (affineLineRestriction x e (applyList (w :: k) (P m)))
      (Complex.I * y n) / read (affineLineRestriction x e (applyList k (P m))) (Complex.I * y n)) atTop
        (𝓝 (weigh H i e (w :: k) (y n) / weigh H i e k (y n))) := by
    have := (ht (w :: k) hwk n).div (ht k hk n) (mul_ne_zero hc (h0 n))
    rwa [mul_div_mul_left _ _ hc] at this
  have hlim := tendsto_finsetSum Finset.univ fun n _ => (((Complex.continuous_im.tendsto _).comp
    (hq n)).neg.div_const (y n)).const_mul (l n)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0, (tendsto_level I).eventually_ge_atTop (k.length + 1)]
    with m hm hd
  have hS : StableAt i (LeeYang.level I m) (P m) := hs m hm
  have hS' := (hS.walk he x hk (by omega)).1
  have hp := hS'.2 e he
  have hn := line_ne_zero hS'.1 hp x
  obtain ⟨d, hd0, hdq⟩ := hS'.resolves (by omega) he hw x
  have hv (n : ι) : -(read (affineLineRestriction x e (applyList (w :: k) (P m)))
      (Complex.I * y n) / read (affineLineRestriction x e (applyList k (P m)))
        (Complex.I * y n)).im / y n =
      ∑ a ∈ (affineLineRestriction x e (applyList k (P m))).roots.toFinset, d a * (1 / (y n ^ 2 + a ^ 2)) := by
    have hi := imaginary (hp.2 x) hn hdq (z := Complex.I * y n) (by simpa using (hy n).ne')
    rw [applyList, hi, neg_neg, show (Complex.I * (y n : ℂ)).im = y n by simp,
      mul_div_cancel_left₀ _ (hy n).ne']
    refine Finset.sum_congr rfl fun a _ => ?_
    have : Complex.normSq (Complex.I * y n - a) = y n ^ 2 + a ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [this, div_eq_mul_one_div]
  simp only [Function.comp_apply]
  simp only [hv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun a ha => ?_
  have hs := mul_nonneg (hd0 a ha) (hl (a ^ 2) (sq_nonneg a))
  rw [Finset.mul_sum] at hs
  exact hs.trans_eq (Finset.sum_congr rfl fun n _ => by ring)

/-- The same inequality for causal directions, where the denominators do not vanish. -/
theorem combine_causal (h : Admits i H) (he : e ∈ causal I i) (hw : w ∈ causal I i)
    (hk : ∀ a ∈ k, a ∈ causal I i) (hy : ∀ n, 0 < y n)
    (hl : ∀ c : ℝ, 0 ≤ c → 0 ≤ ∑ n, l n / (y n ^ 2 + c)) (h0 : ∀ n, weigh H i e k (y n) ≠ 0) :
    0 ≤ ∑ n, l n * (-(weigh H i e (w :: k) (y n) / weigh H i e k (y n)).im / y n) := by
  let u : Axis I N → ℝ := beam (fun _ : I => 1) i
  have hu : u ∈ future I i := future_beam i (fun _ => one_pos)
  have hc (j : List (Axis I N → ℝ)) (n : ι) : Tendsto
      (fun s : ℝ => weigh H i (adjust u s e) (j.map (adjust u s)) (y n)) (𝓝[>] 0)
        (𝓝 (weigh H i e j (y n))) := by
    have hh : Continuous fun s : ℝ => weigh H i (adjust u s e) (j.map (adjust u s)) (y n) :=
      continuous_cmean h.1 ((continuous_tags_adjust i u j).mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_signal_adjust i u e))))
    have := (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [show adjust u 0 = id from funext fun v => by simp [adjust], List.map_id, id] using this
  have hlim := tendsto_finsetSum Finset.univ fun n _ => (((Complex.continuous_im.tendsto _).comp
    ((hc (w :: k) n).div (hc k n) (h0 n))).neg.div_const (y n)).const_mul (l n)
  refine ge_of_tendsto hlim ?_
  have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ n, weigh H i (adjust u s e) (k.map (adjust u s)) (y n) ≠ 0 :=
    eventually_all.mpr fun n => (hc k n).eventually_ne (h0 n)
  filter_upwards [self_mem_nhdsWithin, hne] with s hs hn
  have hm (a : Axis I N → ℝ) (ha : a ∈ causal I i) : adjust u s a ∈ future I i :=
    causal_add_future ha (future_smul hu hs)
  refine combine_future h (hm e he) (hm w hw) (fun a ha => ?_) hy hl hn
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact hm b (hk b hb)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
