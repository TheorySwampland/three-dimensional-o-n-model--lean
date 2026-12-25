module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Root
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Mean
public import ONModel3D.StatisticalMechanics.LeeYang.Zero

/-! The Taylor coefficients of a partition function along a causal imaginary source,
plateau/tilted.md (2). The approximants restricted to the line have no zeros in the
open upper half-plane, so the first two coefficients bound all others. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory
open StatisticalMechanics.LeeYang (prior partition Admits Axis signal future causal along complexEval
  complexLine complexEval_iterate eval_complexLine nonzero_tube causal_add_future future_smul
  continuous_signal beam future_beam signal_add signal_smul dir)
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N} {v w : Axis I N → ℝ}
  {H : (I → Spin N) → ℝ}

/-- The coefficient of order `n` up to its factorial. -/
def taylor (H : (I → Spin N) → ℝ) (a : Fin N) (v w : Axis I N → ℝ) (n : ℕ) : ℂ :=
  cmean H fun σ => signal a w σ ^ n * Complex.exp (Complex.I * signal a v σ)

theorem continuous_cmean (hH : Continuous H) {A : ℝ → (I → Spin N) → ℂ}
    (hA : Continuous fun p : ℝ × (I → Spin N) => A p.1 p.2) : Continuous fun s => cmean H (A s) := by
  have hh : Continuous fun p : ℝ × (I → Spin N) => A p.1 p.2 * (Real.exp (H p.2) : ℂ) :=
    hA.mul (Complex.continuous_ofReal.comp (hH.comp continuous_snd).rexp)
  have hi := continuous_parametric_integral_of_continuous (μ := prior I N)
    (f := fun (s : ℝ) σ => A s σ * (Real.exp (H σ) : ℂ)) hh isCompact_univ
  simp only [Measure.restrict_univ] at hi
  exact hi.div_const _

theorem taylor_future (h : Admits a H) (hv : v ∈ causal I a) (hw : w ∈ future I a)
    (h0 : taylor H a v w 0 ≠ 0) (n : ℕ) :
    ‖taylor H a v w n / (n.factorial * taylor H a v w 0)‖ ≤
      √(3 * ‖taylor H a v w 1 / taylor H a v w 0‖ ^ 2 +
        ‖taylor H a v w 2 / taylor H a v w 0‖) ^ n := by
  obtain ⟨hc, x, P, M, r, _, hp, hr⟩ := h
  let z := along (fun i => (x i : ℂ)) v Complex.I
  let q (m : ℕ) : Polynomial ℂ := complexLine (P m) z w
  let c : ℂ := (Real.exp r * partition H : ℝ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.exp_pos _) (LeeYang.partition_pos hc)).ne'
  have ht (n : ℕ) : Tendsto (fun m => (q m).coeff n) atTop
      (𝓝 (c * taylor H a v w n / n.factorial)) := by
    have ht := ((hr.iterate_dir hw.1 n).uniform hv.1 (r := 1) zero_le_one).tendsto_at
      (x := Complex.I) (by simp)
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have he (m : ℕ) : complexEval z ((dir w)^[n] (P m)) / n.factorial = (q m).coeff n := by
      rw [complexEval_iterate, mul_div_cancel_left₀ _ hn]
    refine ((ht.div_const (n.factorial : ℂ)).congr he).trans (le_of_eq (congrArg 𝓝 ?_))
    congr 1
    rw [taylor, cmean, show c = (Real.exp r : ℂ) * (partition H : ℂ) by simp [c], mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos hc).ne'),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Real.exp_add, Complex.ofReal_mul]
    ring
  have hr' (n : ℕ) : Tendsto (fun m => (q m).coeff n / (q m).coeff 0) atTop
      (𝓝 (taylor H a v w n / (n.factorial * taylor H a v w 0))) := by
    have h0' : c * taylor H a v w 0 / (Nat.factorial 0 : ℂ) ≠ 0 := by simp [hc0, h0]
    refine ((ht n).div (ht 0) h0').trans (le_of_eq (congrArg 𝓝 ?_))
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [Nat.factorial_zero, Nat.cast_one, div_one]
    field_simp
  have h1 := hr' 1
  have h2 := hr' 2
  simp only [Nat.factorial_one, Nat.cast_one, one_mul] at h1
  have hlim := le_of_tendsto_of_tendsto (hr' n).norm
    ((((h1.norm.pow 2).const_mul 3).add (h2.norm.const_mul 2)).sqrt.pow n) (by
      filter_upwards [eventually_gt_atTop 0,
        (ht 0).eventually_ne (show c * taylor H a v w 0 / (Nat.factorial 0 : ℂ) ≠ 0 by simp [hc0, h0])] with m hm h0m
      refine coeff_le h0m (fun t ht => ?_) n
      rw [eval_complexLine]
      refine nonzero_tube (hp m hm).1 ((hp m hm).2 _ (causal_add_future hv (future_smul hw ht))) _
        fun i => ?_
      simp [z, along])
  refine hlim.trans_eq ?_
  congr 3
  rw [Nat.factorial_two, Nat.cast_ofNat, ← div_div, div_right_comm, norm_div, Complex.norm_ofNat]
  ring

theorem taylor_le (h : Admits a H) (hv : v ∈ causal I a) (hw : w ∈ causal I a)
    (h0 : cmean H (fun σ => Complex.exp (Complex.I * signal a v σ)) ≠ 0) (n : ℕ) :
    ‖taylor H a v w n / (n.factorial * taylor H a v w 0)‖ ≤
      √(3 * ‖taylor H a v w 1 / taylor H a v w 0‖ ^ 2 +
        ‖taylor H a v w 2 / taylor H a v w 0‖) ^ n := by
  let u : Axis I N → ℝ := beam (fun _ : I => 1) a
  have hu : u ∈ future I a := future_beam a (fun _ => one_pos)
  have hz (w : Axis I N → ℝ) : taylor H a v w 0 = cmean H
      (fun σ => Complex.exp (Complex.I * signal a v σ)) := by simp [taylor]
  have hc (n : ℕ) : Continuous fun s : ℝ => taylor H a v (w + s • u) n := by
    refine continuous_cmean h.1 ?_
    simp only [signal_add, signal_smul]
    exact ((((continuous_signal a w).comp continuous_snd).add ((Complex.continuous_ofReal.comp
      continuous_fst).mul ((continuous_signal a u).comp continuous_snd))).pow n).mul
        (Complex.continuous_exp.comp (continuous_const.mul ((continuous_signal a v).comp
          continuous_snd)))
  have ht (n : ℕ) : Tendsto (fun s : ℝ => taylor H a v (w + s • u) n) (𝓝[>] 0)
      (𝓝 (taylor H a v w n)) := by
    simpa using ((hc n).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hq (n : ℕ) := (ht n).div_const (cmean H fun σ => Complex.exp (Complex.I * signal a v σ))
  have hn := (ht n).div_const (n.factorial * cmean H fun σ => Complex.exp (Complex.I * signal a v σ))
  rw [hz]
  refine le_of_tendsto_of_tendsto hn.norm
    (((((hq 1).norm.pow 2).const_mul 3).add (hq 2).norm).sqrt.pow n) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have := taylor_future h hv (causal_add_future hw (future_smul hu hs)) (by rw [hz]; exact h0) n
  simpa only [hz] using this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
