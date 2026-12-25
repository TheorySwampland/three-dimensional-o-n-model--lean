module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Rayleigh

/-! The Rayleigh comparison of a stable interaction after finitely many first
order factors `1 + r * signal` with arbitrary real `r`. This replaces the
multiaffine truncation behind large-charge/labelexchange.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics.LeeYang
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (shear StableAt.shear StableAt.rayleigh
  reads_add integrable continuous_signal_adjust continuous_tags_adjust)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (StableAt tags continuous_tags
  reads_tags applyList adjust)

variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N} {x v e w : Axis J N → ℝ} {d : ℕ}
  {P : ℕ → MvPolynomial (Axis J N) ℝ} {W : (J → Spin N) → ℂ} {M : ℝ}
  {H : (J → Spin N) → ℝ} {l : List (ℝ × (Axis J N → ℝ))} {k : List (Axis J N → ℝ)}

omit [Fintype J] in
theorem mixed_none_mul (l : List (J × Fin N)) (Q : MvPolynomial (Axis J N) ℝ) :
    mixed l (MvPolynomial.X none * Q) = MvPolynomial.X none * mixed l Q := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [mixed, ih, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne (show none ≠ some p by simp), zero_mul, zero_add, mixed]

theorem reads_scale (h : Reads i x P W M) (hx : x none = 1) (r : ℝ) :
    Reads i x (fun m => MvPolynomial.C r * (MvPolynomial.X none * P m))
      (fun σ => (r : ℂ) * W σ) (|r| * M) := by
  refine ⟨continuous_const.mul h.1, mul_nonneg (abs_nonneg _) h.2.1, fun l => ?_⟩
  simp only [mixed_C_mul, mixed_none_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hx,
    one_mul, Complex.ofReal_mul, mul_left_comm _ (r : ℂ)]
  refine ⟨fun m => ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((h.2.2 l).1 m) (abs_nonneg _)
  · rw [integral_const_mul]
    exact (h.2.2 l).2.const_mul _

theorem reads_shear (h : Reads i x P W M) (hx : x none = 1) (hv : v none = 0) (r : ℝ) :
    Reads i x (fun m => shear r v (P m)) (fun σ => (1 + (r : ℂ) * signal i v σ) * W σ)
      (M + |r| * (mass v * M)) := by
  have hh := reads_add h (reads_scale (h.differentiate hv) hx r)
  have he (σ : J → Spin N) : (1 + (r : ℂ) * signal i v σ) * W σ =
      W σ + (r : ℂ) * (signal i v σ * W σ) := by ring
  simp_rw [he]
  exact hh

/-- Successive first order factors on polynomials. -/
def shears (l : List (ℝ × (Axis J N → ℝ))) (Q : MvPolynomial (Axis J N) ℝ) :=
  l.foldr (fun p Q => shear p.1 p.2 Q) Q

/-- The product of the first order factors in the spins. -/
def slopes (i : Fin N) (l : List (ℝ × (Axis J N → ℝ))) (σ : J → Spin N) : ℂ :=
  (l.map fun p => 1 + (p.1 : ℂ) * signal i p.2 σ).prod

theorem stable_shears {Q : MvPolynomial (Axis J N) ℝ} (h : StableAt i d Q) (hd : 0 < d)
    (hl : ∀ p ∈ l, p.2 ∈ future J i) : StableAt i d (shears l Q) := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    exact StableAt.shear (ih fun u hu => hl u (List.mem_cons_of_mem p hu)) hd
      (hl p (List.mem_cons_self ..)) _

theorem reads_shears (h : Reads i x P W M) (hx : x none = 1) (hl : ∀ p ∈ l, p.2 none = 0) :
    ∃ B, Reads i x (fun m => shears l (P m)) (fun σ => slopes i l σ * W σ) B := by
  induction l with
  | nil => exact ⟨M, by simpa [shears, slopes] using h⟩
  | cons p l ih =>
    obtain ⟨B, hB⟩ := ih fun u hu => hl u (List.mem_cons_of_mem p hu)
    exact ⟨_, by simpa only [slopes, List.map_cons, List.prod_cons, mul_assoc, shears,
      List.foldr_cons] using reads_shear hB hx (hl p (List.mem_cons_self ..)) p.1⟩

theorem continuous_slopes (i : Fin N) (l : List (ℝ × (Axis J N → ℝ))) :
    Continuous (slopes i l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    exact (continuous_const.add (continuous_const.mul (continuous_signal i p.2))).mul ih

/-- The mean of inserted signals under first order factors. -/
def sheared (H : (J → Spin N) → ℝ) (i : Fin N) (l : List (ℝ × (Axis J N → ℝ)))
    (k : List (Axis J N → ℝ)) : ℝ :=
  mean H (fun σ => (slopes i l σ * tags i k σ).re)

theorem shear_limit (hH : Continuous H) {r : ℝ} (hx : x none = 1)
    (hr : Reads i x P (fun σ => (Real.exp (H σ + r) : ℂ)) M)
    (hl : ∀ p ∈ l, p.2 none = 0) (hk : ∀ u ∈ k, u none = 0) :
    Tendsto (fun m => MvPolynomial.eval x (applyList k (shears l (P m)))) atTop
      (𝓝 (Real.exp r * partition H * sheared H i l k)) := by
  obtain ⟨_, ha⟩ := reads_shears hr hx hl
  obtain ⟨_, hb⟩ := reads_tags ha hk
  have ht := (Complex.continuous_re.tendsto _).comp hb.tendsto
  simp only [Function.comp_def, Complex.ofReal_re] at ht
  refine ht.trans (le_of_eq (congrArg 𝓝 ?_))
  have hi := integral_re (integrable hb.1)
  simp only [RCLike.re_to_complex] at hi
  rw [← hi, sheared, mean, mul_assoc, mul_div_cancel₀ _ (StatisticalMechanics.LeeYang.partition_pos hH).ne',
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : tags i k σ * (slopes i l σ * (Real.exp (H σ + r) : ℂ)) =
      (Real.exp (H σ + r) : ℂ) * (slopes i l σ * tags i k σ) := by ring
  dsimp only
  rw [he, Complex.re_ofReal_mul, Real.exp_add]
  ring

theorem sheared_future [Nonempty J] (h : Admits i H) (he : e ∈ future J i) (hw : w ∈ future J i)
    (hl : ∀ p ∈ l, p.2 ∈ future J i) (hk : ∀ u ∈ k, u ∈ future J i) :
    sheared H i l (e :: w :: k) * sheared H i l k ≤
      sheared H i l (w :: k) * sheared H i l (e :: k) := by
  obtain ⟨hH, x, P, M, r, hx, hs, hr⟩ := h
  have hL (j : List (Axis J N → ℝ)) (hj : ∀ u ∈ j, u ∈ future J i) :=
    shear_limit hH hx hr (fun p hp => (hl p hp).1) (fun u hu => (hj u hu).1)
  have hwk : ∀ u ∈ w :: k, u ∈ future J i := List.forall_mem_cons.mpr ⟨hw, hk⟩
  have hek : ∀ u ∈ e :: k, u ∈ future J i := List.forall_mem_cons.mpr ⟨he, hk⟩
  have hewk : ∀ u ∈ e :: w :: k, u ∈ future J i := List.forall_mem_cons.mpr ⟨he, hwk⟩
  have hq := le_of_tendsto_of_tendsto ((hL _ hewk).mul (hL k hk)) ((hL _ hwk).mul (hL _ hek))
    (by
      filter_upwards [eventually_gt_atTop 0, (tendsto_level J).eventually_ge_atTop (k.length + 1)]
        with m hm hd
      have ht : StableAt i (level J m) (shears l (P m)) := stable_shears (hs m hm) (by omega) hl
      exact StableAt.rayleigh (ht.walk he x hk (by omega)).1 he hw x)
  have hc : 0 < Real.exp r * partition H := mul_pos (Real.exp_pos _) (StatisticalMechanics.LeeYang.partition_pos hH)
  rw [mul_mul_mul_comm _ (sheared H i l (e :: w :: k)),
    mul_mul_mul_comm _ (sheared H i l (w :: k))] at hq
  exact le_of_mul_le_mul_left hq (mul_pos hc hc)

theorem continuous_slopes_adjust (i : Fin N) (u : Axis J N → ℝ)
    (l : List (ℝ × (Axis J N → ℝ))) :
    Continuous fun p : ℝ × (J → Spin N) =>
      slopes i (l.map fun q => (q.1, adjust u p.1 q.2)) p.2 := by
  induction l with
  | nil => exact continuous_const
  | cons q l ih =>
    have hq : Continuous fun p : ℝ × (J → Spin N) =>
        1 + (q.1 : ℂ) * signal i (adjust u p.1 q.2) p.2 :=
      continuous_const.add (continuous_const.mul (continuous_signal_adjust i u q.2))
    exact hq.mul ih

theorem sheared_adjust (hH : Continuous H) (i : Fin N) (u : Axis J N → ℝ)
    (l : List (ℝ × (Axis J N → ℝ))) (k : List (Axis J N → ℝ)) :
    Tendsto (fun s => sheared H i (l.map fun q => (q.1, adjust u s q.2)) (k.map (adjust u s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (sheared H i l k)) := by
  have hc : Continuous fun s : ℝ =>
      sheared H i (l.map fun q => (q.1, adjust u s q.2)) (k.map (adjust u s)) := by
    have hh : Continuous fun p : ℝ × (J → Spin N) =>
        (slopes i (l.map fun q => (q.1, adjust u p.1 q.2)) p.2 *
          tags i (k.map (adjust u p.1)) p.2).re * Real.exp (H p.2) :=
      (Complex.continuous_re.comp ((continuous_slopes_adjust i u l).mul
        (continuous_tags_adjust i u k))).mul
        (Real.continuous_exp.comp (hH.comp continuous_snd))
    have hi := continuous_parametric_integral_of_continuous (μ := prior J N)
      (f := fun (s : ℝ) σ => (slopes i (l.map fun q => (q.1, adjust u s q.2)) σ *
        tags i (k.map (adjust u s)) σ).re * Real.exp (H σ)) hh isCompact_univ
    simp only [Measure.restrict_univ] at hi
    exact hi.div_const _
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [show adjust u 0 = id from funext fun v => by simp [adjust], List.map_id, id,
    Prod.mk.eta, List.map_id'] using ht

/-- Rayleigh comparison for causal directions with causal first order factors
of arbitrary real size and causal insertions. -/
theorem sheared_causal [Nonempty J] (h : Admits i H) (he : e ∈ causal J i) (hw : w ∈ causal J i)
    (hl : ∀ p ∈ l, p.2 ∈ causal J i) (hk : ∀ u ∈ k, u ∈ causal J i) :
    sheared H i l (e :: w :: k) * sheared H i l k ≤
      sheared H i l (w :: k) * sheared H i l (e :: k) := by
  let u := beam (fun _ : J => 1) i
  have hu : u ∈ future J i := future_beam i (fun _ => one_pos)
  have ht (j) := sheared_adjust h.1 i u l j
  refine le_of_tendsto_of_tendsto ((ht _).mul (ht _)) ((ht _).mul (ht _)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hm (a : Axis J N → ℝ) (ha : a ∈ causal J i) : adjust u s a ∈ future J i :=
    causal_add_future ha (future_smul hu hs)
  refine sheared_future h (hm e he) (hm w hw) (fun p hp => ?_) (fun a ha => ?_)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hm _ (hl q hq)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hm b (hk b hb)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
