module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.ConvexFirst

/-! The derivative of the fourth insertion at zero field, plateau/score.md (4). The
ratio with one label of the window is convex in the strength of the label at the
site, and all Taylor coefficients of the remainder have one sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter Set
open scoped Topology

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}
  {g d : I → ℝ} {P P' M : List (I → ℝ)}

/-- Consecutive derivatives of a log-concave family with nonnegative terms. -/
theorem chain_le {F : ℕ → ℝ → ℝ} (hd : ∀ k s, HasDerivAt (F k) (F (k + 1) s) s)
    (h0 : ∀ k s, 0 ≤ s → 0 ≤ F k s)
    (hl : ∀ k s, 0 ≤ s → F (k + 2) s * F k s ≤ F (k + 1) s * F (k + 1) s) (k : ℕ) :
    F (k + 1) 0 * F 0 0 ≤ F k 0 * F 1 0 := by
  rcases (h0 (k + 1) 0 le_rfl).eq_or_lt with hz | hz
  · rw [← hz, zero_mul]; exact mul_nonneg (h0 _ _ le_rfl) (h0 _ _ le_rfl)
  have hc (k : ℕ) : ContinuousOn (F k) (Ici 0) := fun s _ => (hd k s).continuousAt.continuousWithinAt
  have hpos : ∀ n ≤ k + 1, ∀ s, 0 < s → 0 < F (k + 1 - n) s := by
    intro n
    induction n with
    | zero =>
      exact fun _ s hs => hz.trans_le (monotoneOn_of_deriv_nonneg (convex_Ici 0) (hc (k + 1))
        (fun s _ => (hd (k + 1) s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [interior_Ici] at hs; rw [(hd (k + 1) s).deriv]; exact h0 _ s (le_of_lt hs))
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs.le)
    | succ n ih =>
      intro hn s hs
      have h := ih (by omega)
      rw [show k + 1 - n = k + 1 - (n + 1) + 1 by omega] at h
      exact (h0 _ 0 le_rfl).trans_lt (strictMonoOn_of_deriv_pos (convex_Ici 0) (hc _)
        (fun s hs => by rw [interior_Ici] at hs; rw [(hd _ s).deriv]; exact h s hs)
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs)
  have hm (s : ℝ) (hs : 0 < s) : ∀ m ≤ k, F (m + 1) s * F 0 s ≤ F m s * F 1 s := by
    intro m
    induction m with
    | zero => exact fun _ => (mul_comm _ _).le
    | succ m ih =>
      intro hmk
      have h1 : 0 < F m s := by
        have h := hpos (k + 1 - m) (by omega) s hs
        rwa [show k + 1 - (k + 1 - m) = m by omega] at h
      have h2 := ih (by omega)
      have h3 := hl m s hs.le
      have h4 := h0 0 s hs.le
      have h5 := h0 (m + 1) s hs.le
      refine le_of_mul_le_mul_right ?_ h1
      calc F (m + 1 + 1) s * F 0 s * F m s = F (m + 2) s * F m s * F 0 s := by ring
        _ ≤ F (m + 1) s * F (m + 1) s * F 0 s := mul_le_mul_of_nonneg_right h3 h4
        _ = F (m + 1) s * (F (m + 1) s * F 0 s) := by ring
        _ ≤ F (m + 1) s * (F m s * F 1 s) := mul_le_mul_of_nonneg_left h2 h5
        _ = _ := by ring
  have ht (k : ℕ) : Tendsto (F k) (𝓝[>] 0) (𝓝 (F k 0)) :=
    (hd k 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto ((ht _).mul (ht 0)) ((ht _).mul (ht 1))
    (eventually_nhdsWithin_of_forall fun s hs => hm s hs k le_rfl)

theorem compare_deriv {A A' B B' : ℝ → ℝ} (hA : ∀ s, HasDerivAt A (A' s) s)
    (hB : ∀ s, HasDerivAt B (B' s) s) (h0 : B 0 ≤ A 0) (h : ∀ s, 0 ≤ s → B' s ≤ A' s) {s : ℝ}
    (hs : 0 ≤ s) : B s ≤ A s := by
  have hd (s : ℝ) := (hA s).fun_sub (hB s)
  have hm : MonotoneOn (fun s => A s - B s) (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Ici] at hs
      rw [(hd s).deriv]
      exact sub_nonneg.mpr (h s (le_of_lt hs)))
  have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  dsimp only at this
  linarith

/-- The Taylor bound with five derivatives of one sign. -/
theorem taylor_four {A : ℕ → ℝ → ℝ} (hd : ∀ k s, HasDerivAt (A k) (A (k + 1) s) s)
    (h : ∀ k ≤ 5, ∀ s, 0 ≤ s → 0 ≤ A k s) {s : ℝ} (hs : 0 ≤ s) :
    s * A 1 0 + s ^ 4 / 24 * A 4 0 ≤ A 0 s := by
  have h4 : ∀ s, 0 ≤ s → A 4 0 ≤ A 4 s := fun s hs => compare_deriv (hd 4)
    (fun s => hasDerivAt_const s (A 4 0)) le_rfl (h 5 le_rfl) hs
  have h3 : ∀ s, 0 ≤ s → s * A 4 0 ≤ A 3 s := fun s hs => compare_deriv (hd 3)
    (B' := fun _ => A 4 0) (fun s => by simpa using (hasDerivAt_id s).mul_const (A 4 0))
    (by simpa using h 3 (by norm_num) 0 le_rfl) h4 hs
  have h2 : ∀ s, 0 ≤ s → s ^ 2 / 2 * A 4 0 ≤ A 2 s := fun s hs => compare_deriv (hd 2)
    (B' := fun s => s * A 4 0) (fun s => by
      refine (((hasDerivAt_pow 2 s).div_const 2).mul_const (A 4 0)).congr_deriv ?_
      norm_num) (by simpa using h 2 (by norm_num) 0 le_rfl) h3 hs
  have h1 : ∀ s, 0 ≤ s → A 1 0 + s ^ 3 / 6 * A 4 0 ≤ A 1 s := fun s hs => compare_deriv (hd 1)
    (B' := fun s => s ^ 2 / 2 * A 4 0) (fun s => by
      refine ((((hasDerivAt_pow 3 s).div_const 6).mul_const (A 4 0)).const_add (A 1 0)).congr_deriv ?_
      simp only [show 3 - 1 = 2 from rfl]
      push_cast
      ring) (by simp) h2 hs
  exact compare_deriv (hd 0) (B := fun s => s * A 1 0 + s ^ 4 / 24 * A 4 0)
    (B' := fun s => A 1 0 + s ^ 3 / 6 * A 4 0) (fun s => by
      refine (((hasDerivAt_id s).mul_const (A 1 0)).add
        (((hasDerivAt_pow 4 s).div_const 24).mul_const (A 4 0))).congr_deriv ?_
      simp only [show 4 - 1 = 3 from rfl]
      push_cast
      ring) (by simpa using h 0 (by norm_num) 0 le_rfl) h1 hs

theorem load_perm (p q : I → ℝ) (h : P.Perm P') :
    load u v J i j p q P M = load u v J i j p q P' M := by
  have he : loaded (N := N) i j p q P M = loaded i j p q P' M := by
    funext σ
    rw [loaded, loaded, Multiset.coe_eq_coe.mpr h]
  rw [load, load, he]

variable (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)

include hij hJ

/-- The fourth coefficient of the remainder. The first one is the loss. -/
theorem jet_bound [Nonempty I] (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : ∀ k ≤ 4, 0 < load u v J i j 0 g (List.replicate k d) []) :
    load u v J i j 0 g [g] [] * load u v J i j 0 g (List.replicate 4 d) [] -
      load u v J i j 0 g (g :: List.replicate 4 d) [] ≤
    24 * load u v J i j 0 g [d] [] ^ 3 *
      (load u v J i j 0 g [g] [] * load u v J i j 0 g [d] [] - load u v J i j 0 g [g, d] []) := by
  let V := load u v J i j 0 g [g] []
  let w := load u v J i j 0 g [d] []
  let L (k : ℕ) (r : ℝ) : ℝ := load u v J i j (r • d) g (List.replicate k d) []
  let D (k : ℕ) (r : ℝ) : ℝ := load u v J i j (r • d) g (g :: List.replicate k d) []
  have hrep (k : ℕ) : ∀ f ∈ List.replicate k d, 0 ≤ f := fun f hf => by
    rw [List.eq_of_mem_replicate hf]; exact hd
  have hrd (r : ℝ) (hr : 0 ≤ r) : 0 ≤ r • d := smul_nonneg hr hd
  have hLd (k : ℕ) (r : ℝ) : HasDerivAt (L k) (L (k + 1) r) r := deriv_load u v J i j d g _ [] r
  have hDd (k : ℕ) (r : ℝ) : HasDerivAt (D k) (D (k + 1) r) r :=
    (deriv_load u v J i j d g _ [] r).congr_deriv (load_perm _ _ (List.Perm.swap ..))
  have hLp (k : ℕ) (hk : k ≤ 4) (r : ℝ) (hr : 0 ≤ r) : 0 < L k r := by
    have h0 : 0 < L k 0 := by simpa [L] using hC k hk
    exact h0.trans_le (compare_deriv (hLd k) (fun s => hasDerivAt_const s (L k 0)) le_rfl
      (fun s hs => load_nonneg hij hJ (hrd s hs) hg (hrep _) (by simp)) hr)
  have hrow (r : ℝ) (hr : 0 ≤ r) : D 0 r ≤ V * L 0 r := load_row hij hJ (hrd r hr) hg hg
  have hDL : ∀ k ≤ 5, ∀ r, 0 ≤ r → D k r ≤ V * L k r := by
    intro k
    induction k with
    | zero => exact fun _ => hrow
    | succ k ih =>
      intro hk r hr
      have h1 := ih (by omega) r hr
      have hp := hLp k (by omega) r hr
      have h2 : D (k + 1) r * L k r ≤ D k r * L (k + 1) r := by
        have h := load_rayleigh (u := u) (v := v) (P := List.replicate k d) (M := []) hij hJ (r • d) g
          hd hg (hrep k) (by simp)
        rwa [load_perm (P' := g :: d :: List.replicate k d) _ _ (List.Perm.swap ..)] at h
      have h3 : 0 ≤ L (k + 1) r := load_nonneg hij hJ (hrd r hr) hg (hrep _) (by simp)
      refine le_of_mul_le_mul_right (h2.trans ((mul_le_mul_of_nonneg_right h1 h3).trans_eq ?_)) hp
      ring
  have hz (Q : List (I → ℝ)) : load u v J i j ((0 : ℝ) • d) g Q [] = load u v J i j 0 g Q [] := by
    rw [zero_smul]
  let b := V * w - load u v J i j 0 g [g, d] []
  have hjet (r : ℝ) (hr : 0 ≤ r) := taylor_four (A := fun k r => V * L k r - D k r)
    (fun k r => ((hLd k r).const_mul V).sub (hDd k r))
    (fun k hk r hr => sub_nonneg.mpr (hDL k hk r hr)) hr
  have hb (r : ℝ) : V * L 1 0 - D 1 0 = b := by
    change V * load u v J i j ((0 : ℝ) • d) g [d] [] - load u v J i j ((0 : ℝ) • d) g [g, d] [] = b
    rw [hz, hz]
  have hK (r : ℝ) (hr : 0 < r) : V * L 0 r - D 0 r ≤ r * b * L 0 r := by
    have hpos := fun s hs => load_pos (u := u) (v := v) hij hJ hd hg (s := s) hs
    have hc := quotient_convex (u := u) (v := v) hij hJ hd hg hg (P := []) (by simp) hpos
    have hdq : HasDerivAt (quotient u v J i j d g g []) (-b) 0 := by
      refine ((deriv_load u v J i j d g [g] [] 0).div (deriv_load u v J i j d g [] [] 0)
        (hpos 0 le_rfl).ne').congr_deriv ?_
      rw [hz, hz, hz, hz, load_one hij, load_perm (P' := [g, d]) _ _ (List.Perm.swap ..)]
      simp only [b, V, w]
      ring
    have h := tangent_convex hc hdq hr
    have h0 : quotient u v J i j d g g [] 0 = V := by
      rw [quotient, hz, hz, load_one hij, div_one]
    have h1 : quotient u v J i j d g g [] r = D 0 r / L 0 r := rfl
    rw [h0, h1, le_div_iff₀ (hLp 0 (by norm_num) r hr.le)] at h
    linarith
  have hw : 0 < w := hC 1 (by norm_num)
  have hb0 : 0 ≤ b := by rw [← hb 0]; exact sub_nonneg.mpr (hDL 1 (by norm_num) 0 le_rfl)
  have hgrow : L 0 (3 / w) ≤ Real.exp 3 := by
    have h := load_growth (u := u) (v := v) hij hJ le_rfl hg hd (div_pos three_pos hw).le
    rw [zero_add, load_one hij, one_mul, div_mul_cancel₀ _ hw.ne'] at h
    exact h
  have he : Real.exp 3 ≤ 27 := by
    have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      _ = 27 := by norm_num
  have hr : 0 < 3 / w := div_pos three_pos hw
  have h1 := hjet (3 / w) hr.le
  have h2 := hK (3 / w) hr
  rw [hb 0] at h1
  have h3 : 3 / w * b * L 0 (3 / w) ≤ 3 / w * b * 27 :=
    mul_le_mul_of_nonneg_left (hgrow.trans he) (mul_nonneg hr.le hb0)
  have h4 : (3 / w) ^ 4 / 24 * (V * L 4 0 - D 4 0) ≤ 3 / w * b * 26 := by linarith
  have h5 : V * L 4 0 - D 4 0 ≤ 24 * w ^ 3 * b := by
    have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 24 * (w / 3) ^ 4 by positivity)
    have e1 : 24 * (w / 3) ^ 4 * ((3 / w) ^ 4 / 24 * (V * L 4 0 - D 4 0)) = V * L 4 0 - D 4 0 := by
      field_simp
    have e2 : 24 * (w / 3) ^ 4 * (3 / w * b * 26) = 624 / 27 * (w ^ 3 * b) := by
      field_simp; ring
    rw [e1, e2] at h6
    have : 0 ≤ w ^ 3 * b := mul_nonneg (pow_nonneg hw.le 3) hb0
    linarith
  simp only [L, D, hz] at h5
  exact h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
