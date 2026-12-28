module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Tail

/-! Use an arbitrary initial height in the wave schedule. The initial
variation is paid once at the top scale. In particular the same estimates
hold on any chart whose differential has no zeros. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface

open NonGaussian Budget Height.Wave

def level (F : Space → ℝ) (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ) (L : List Segment) :=
  F ∘ compose ω δ k₀ k L

def partialLevel (F : Space → ℝ) (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ)
    (L : List Segment) (s : Segment) (n : ℕ) :=
  level F ω δ k₀ k L ∘ block ω (amplitude δ k₀ k s) s.v n

variable {X : ℕ → ℝ} {δ η : ℝ} {k₀ k J N n j i : ℕ} {s : Segment}
    {L M : List Segment} {F : Space → ℝ} {x z : Space}

theorem level_congr {ω ω' : ℕ → Coeff} (hL : Admissible X η k₀ k J N L)
    (hk₀ : 0 < k₀) (he : ∀ s ∈ L, ∀ j, s.u < j → j ≤ s.v → ω j = ω' j)
    (δ : ℝ) (F : Space → ℝ) : level F ω δ k₀ k L = level F ω' δ k₀ k L := by
  funext y
  rw [level,level,Function.comp_apply,Function.comp_apply,compose_congr hL hk₀ he]

theorem level_append (F : Space → ℝ) (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ)
    (L M : List Segment) (x : Space) :
    level F ω δ k₀ k (L ++ M) x = level F ω δ k₀ k L (compose ω δ k₀ k M x) := by
  rw [level,level,Function.comp_apply,Function.comp_apply,compose_append]

theorem level_last (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ) (L : List Segment)
    (s : Segment) :
    level F ω δ k₀ k (L ++ [s]) = level F ω δ k₀ k L ∘
      block ω (amplitude δ k₀ k s) s.v (layers k s) := by
  funext x
  rw [level_append]
  rfl

theorem variation (hL : Admissible X η k₀ k J N L)
    (hF : Variation F N (48*δ)) (hnN : n ≤ N) (hk₀ : 0 < k₀) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hsm : 12*(δ + 1/(k₀:ℝ)^2) ≤ 1/10)
    (hn : ∀ s ∈ L, n ≤ s.u)
    (hj : ∀ s ∈ L, s.long = false → n+j ≤ s.u) (ω : ℕ → Coeff) :
    Variation (level F ω δ k₀ k L) n (variationCost δ (1/(k₀:ℝ)^2) j) := by
  have he : (0:ℝ) ≤ 1/(k₀:ℝ)^2 := by positivity
  induction L using List.reverseRecOn generalizing n j with
  | nil =>
    have hp : Variation F N (variationCost δ 0 0) := by simpa [variationCost] using hF
    refine (hp.skip hnN hδ le_rfl).mono ?_
    unfold variationCost
    rw [zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  | append_singleton L s ih =>
    have hm := hL.sublist (List.sublist_append_left L [s])
    have ho (t) (ht : t ∈ L) := ((List.pairwise_append.mp hL.ordered).2.2 t ht s List.mem_cons_self).1
    have hvN := hL.bounded s (by simp)
    have hs := hL.valid s (by simp)
    have hu := hn s (by simp)
    rw [level_last,amplitude,layers]
    cases hl : s.long with
    | false =>
      have hgap := hj s (by simp) hl
      have hv := hs.lt hk₀ hk
      have h := ih hm hvN ho (j := 0) (fun t ht _ => ho t ht)
      obtain ⟨v,hv'⟩ := Nat.exists_eq_succ_of_ne_zero (show s.v ≠ 0 by omega)
      rw [hv'] at h ⊢
      exact ((h.short hδ he (by linarith only [hsm,hδ]) ω).skip
        (by omega : n ≤ v) hδ he).mono (cost_anti δ he (by omega))
    | true =>
      have hv : s.u + k = s.v := by
        unfold Segment.Valid at hs
        rw [ite_eq_left hl] at hs
        exact hs.1
      have h := ih hm hvN ho (j := n+j-s.v) (by
        intro t ht ht'
        have := hj t (List.mem_append_left _ ht) ht'
        have := ho t ht
        omega)
      have ht : δ / (k:ℝ) ≤ δ := div_le_self hδ (by exact_mod_cast hk)
      have hw := h.waves (by omega : k ≤ s.v) hδ he (by positivity : 0 ≤ δ / (k:ℝ))
        ht (by linarith only [hsm,ht,he]) ω
      exact (hw.skip (by omega : n ≤ s.v-k) hδ he).mono (cost_anti δ he (by omega))

theorem before (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : 12*(δ+1/(k₀:ℝ)^2) ≤ 1/10)
    (ω : ℕ → Coeff) :
    Variation (level F ω δ k₀ k L) s.v (variationCost δ (1/(k₀:ℝ)^2) (if s.long then J else 0)) := by
  have ho (t) (ht : t ∈ L) := (List.pairwise_append.mp hL.ordered).2.2 t ht s List.mem_cons_self
  refine variation (hL.sublist (List.sublist_append_left _ _)) hF (hL.bounded s (by simp)) hk₀ hk hδ hsm
    (fun t ht => (ho t ht).1) ?_ ω
  intro t ht h
  split
  · exact (ho t ht).2 h ‹s.long = true›
  · exact (ho t ht).1

theorem partial_gradient (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hn : n ≤ layers k s) (ω : ℕ → Coeff) (hx : ‖x-z‖ ≤ 31 * (2:ℝ)^s.v) :
    ‖fderiv ℝ (partialLevel F ω δ k₀ k L s n) x - fderiv ℝ (level F ω δ k₀ k L) z‖ ≤
      3100 * error δ k₀ J s * ‖fderiv ℝ (level F ω δ k₀ k L) z‖ := by
  have h := before hL hF hk₀ hk hδ (by linarith only [hsm]) ω
  obtain ⟨ha,hb⟩ := error_bounds hδ hk hn J k₀
  have ht := amplitude_nonneg hδ k₀ k s
  have he := (mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)).trans ha
  refine (h.local_gradient ω (cost_nonneg hδ (by positivity) _) ht
    (by linarith only [ha,hb,hsm] : 12 * amplitude δ k₀ k s * n ≤ 1/2) hx).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change 64 * (48 * error δ k₀ J s) + _ ≤ _
  linarith only [ha,he]

theorem partial_lipschitz (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hn : n ≤ layers k s) (ω : ℕ → Coeff) {y : Space}
    (hx : ‖x-z‖ ≤ 31 * (2:ℝ)^s.v) (hy : ‖y-z‖ ≤ 31 * (2:ℝ)^s.v) :
    |partialLevel F ω δ k₀ k L s n x - partialLevel F ω δ k₀ k L s n y| ≤
      2 * ‖fderiv ℝ (level F ω δ k₀ k L) z‖ * ‖x-y‖ := by
  have hbound (u) (hu : u ∈ Metric.closedBall z (31 * (2:ℝ)^s.v)) :
      ‖fderiv ℝ (partialLevel F ω δ k₀ k L s n) u‖ ≤
        2 * ‖fderiv ℝ (level F ω δ k₀ k L) z‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hu
    have ht := partial_gradient hL hF hk₀ hk hδ hsm hn ω hu
    have hcost := (error_bounds hδ hk hn J k₀).2.trans hsm
    have he := ht.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hcost] : 3100 * error δ k₀ J s ≤ 1) (norm_nonneg _))
    linarith only [he,norm_sub_norm_le (fderiv ℝ (partialLevel F ω δ k₀ k L s n) u)
      (fderiv ℝ (level F ω δ k₀ k L) z)]
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall z _).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => ((hF.diff.comp (differentiable_compose ω δ k₀ k L)).comp
      (differentiable_block ω (amplitude δ k₀ k s) s.v n)) u) hbound
    (by rwa [Metric.mem_closedBall,dist_eq_norm]) (by rwa [Metric.mem_closedBall,dist_eq_norm])

theorem partial_end (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ)
    (L : List Segment) (s : Segment) :
    partialLevel F ω δ k₀ k L s (layers k s) = level F ω δ k₀ k (L ++ [s]) :=
  (level_last ω δ k₀ k L s).symm

theorem tail (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : ℕ → Coeff) (hx : ‖x-z‖ ≤ 16 * (2:ℝ)^s.v) :
    |level F ω δ k₀ k (L ++ s::M) x - level F ω δ k₀ k (L ++ [s]) x| ≤
      48 * (δ + 1/(k₀:ℝ)^2) * (2:ℝ)^s.u * ‖fderiv ℝ (level F ω δ k₀ k L) z‖ := by
  have hh := hL.sublist (List.sublist_append_right L (s::M))
  have hu := (hh.valid s List.mem_cons_self).lt hk₀ hk
  let y := compose ω δ k₀ k M x
  have hd : ‖y-x‖ ≤ 24 * (δ + 1/(k₀:ℝ)^2) * (2:ℝ)^s.u :=
    norm_compose_sub_le ω hh.tail hδ hk₀ hk x
  have hy : ‖y-z‖ ≤ 31 * (2:ℝ)^s.v := by
    have := mul_le_mul_of_nonneg_right hsm (show 0 ≤ (2:ℝ)^s.u by positivity)
    linarith only [this,hd,hx,Height.dyadic_le hu.le,norm_sub_le_norm_sub_add_norm_sub y x z,
      norm_nonneg (x-z)]
  have ht := partial_lipschitz hL hF hk₀ hk hδ hsm (le_refl (layers k s)) ω hy
    (by linarith only [hx,norm_nonneg (x-z)] : ‖x-z‖ ≤ 31*(2:ℝ)^s.v)
  rw [partial_end] at ht
  rw [show L ++ s::M = (L ++ [s]) ++ M by simp,level_append]
  exact ht.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))

theorem intermediate (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : ℕ → Coeff) (hi : i ≤ j) (hj : j ≤ layers k s) (hx : ‖x-z‖ ≤ 16*(2:ℝ)^s.v) :
    |partialLevel F ω δ k₀ k L s j x - partialLevel F ω δ k₀ k L s i x| ≤
      24 * error δ k₀ J s * (2:ℝ)^(s.v-i) * ‖fderiv ℝ (level F ω δ k₀ k L) z‖ := by
  let y := block ω (amplitude δ k₀ k s) (s.v-i) (j-i) x
  have ht : j-i ≤ layers k s := by omega
  have hd : ‖y-x‖ ≤ 12 * error δ k₀ J s * (2:ℝ)^(s.v-i) := by
    refine (norm_block_sub_le ω (amplitude_nonneg hδ k₀ k s) _ _ x).trans ?_
    rw [mul_assoc 12]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (error_bounds hδ hk ht J k₀).1 (by norm_num)) (by positivity)
  have hy : ‖y-z‖ ≤ 31 * (2:ℝ)^s.v := by
    have h := mul_le_mul_of_nonneg_right ((error_bounds hδ hk ht J k₀).2.trans hsm)
      (show 0 ≤ (2:ℝ)^(s.v-i) by positivity)
    linarith only [h,hd,hx,Height.dyadic_le (Nat.sub_le s.v i),
      norm_sub_le_norm_sub_add_norm_sub y x z,norm_nonneg (x-z)]
  have he : partialLevel F ω δ k₀ k L s j x = partialLevel F ω δ k₀ k L s i y := by
    simp only [partialLevel,Function.comp_apply,y,← block_add,Nat.add_sub_of_le hi]
  rw [he]
  refine (partial_lipschitz hL hF hk₀ hk hδ hsm (hi.trans hj) ω hy ?_).trans
    ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))
  linarith only [hx,norm_nonneg (x-z)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface
