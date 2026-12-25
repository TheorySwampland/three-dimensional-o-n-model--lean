module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Form

/-! Joint stability of polynomials truncated in both sign groups, continuity/cone-source.md.
Every label has its own factors `(1 + w c / n * leg c) ^ n`. The mean of the product is a
polynomial with nonnegative coefficients, and it is bounded below when all variables lie in
the open right half plane. A single form `bi m` or a truncation of `∑ c m * bi m` does not
have this property: for two uncoupled sites `bi 1 x y` is a multiple of `x 0 y 0 + x 1 y 1`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open scoped ComplexConjugate
open StatisticalMechanics.LeeYang (prior partition signal causal Axis)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product

variable {I E A B : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype B] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {f : A → I → ℝ} {g : B → I → ℝ} {n : ℕ}

/-- The label of a variable, positive for the first group and negative for the second. -/
def leg (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ) (c : A ⊕ B) (σ : I → Spin N) : ℂ :=
  c.elim (fun a => value i j (f a) σ) fun b => conj (value i j (g b) σ)

/-- The form of degree `n` in both groups. -/
def bi (u v : E → I) (J : E → ℝ) (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ) (n : ℕ)
    (x : A → ℂ) (y : B → ℂ) : ℂ :=
  average u v J fun σ => inner i j f x σ ^ n * outer i j g y σ ^ n

/-- The polynomial truncated in both groups. -/
def joint (u v : E → I) (J : E → ℝ) (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ) (n : ℕ)
    (w : A ⊕ B → ℂ) : ℂ :=
  average u v J fun σ => ∏ c, (1 + w c / n * leg i j f g c σ) ^ n

/-- The mean of the exponential source. -/
def total (u v : E → I) (J : E → ℝ) (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ)
    (w : A ⊕ B → ℂ) : ℂ :=
  average u v J fun σ => Complex.exp (∑ c, w c * leg i j f g c σ)

theorem total_eq (x : A → ℂ) (y : B → ℂ) : total u v J i j f g (Sum.elim x y) =
    average u v J fun σ => Complex.exp (inner i j f x σ + outer i j g y σ) := by
  simp only [total, Fintype.sum_sum_type, leg, Sum.elim_inl, Sum.elim_inr, inner, outer]

omit [Fintype A] [Fintype B] in
theorem continuous_leg (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ) (c : A ⊕ B) :
    Continuous (leg i j f g c) := by
  rcases c with a | b
  · exact continuous_value i j (f a)
  · exact Complex.continuous_conj.comp (continuous_value i j (g b))

/-- The expansion of the single form into tables. -/
theorem bi_expand (hij : i ≠ j) (f : A → I → ℝ) (g : B → I → ℝ) (n : ℕ) (x : A → ℂ) (y : B → ℂ) :
    bi u v J i j f g n x y = ∑ s : Fin n → A, ∑ r : Fin n → B,
      ((∏ m, x (s m)) * ∏ m, y (r m)) * (table u v J i j (Finset.univ.val.map fun m => f (s m))
        (Finset.univ.val.map fun m => g (r m)) : ℂ) := by
  have he (σ : I → Spin N) : inner i j f x σ ^ n * outer i j g y σ ^ n =
      ∑ s : Fin n → A, ∑ r : Fin n → B, ((∏ m, x (s m)) * ∏ m, y (r m)) *
        labels i j (Finset.univ.val.map fun m => f (s m)) (Finset.univ.val.map fun m => g (r m)) σ
      := by
    rw [inner, outer, Fintype.sum_pow, Fintype.sum_pow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_mul_mul_comm]
    simp only [labels, Multiset.map_map, Function.comp_def]
    rfl
  have hc (s : Fin n → A) (r : Fin n → B) : Continuous fun σ : I → Spin N =>
      ((∏ m, x (s m)) * ∏ m, y (r m)) * labels i j (Finset.univ.val.map fun m => f (s m))
        (Finset.univ.val.map fun m => g (r m)) σ :=
    continuous_const.mul (continuous_labels i j _ _)
  simp only [bi, he]
  rw [average_sum (F := fun (s : Fin n → A) σ => ∑ r : Fin n → B,
    ((∏ m, x (s m)) * ∏ m, y (r m)) * labels i j (Finset.univ.val.map fun m => f (s m))
      (Finset.univ.val.map fun m => g (r m)) σ) _ fun s _ => continuous_finsetSum _ fun r _ => hc s r]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [average_sum (F := fun (r : Fin n → B) σ => ((∏ m, x (s m)) * ∏ m, y (r m)) *
    labels i j (Finset.univ.val.map fun m => f (s m)) (Finset.univ.val.map fun m => g (r m)) σ) _
      fun r _ => hc s r]
  exact Finset.sum_congr rfl fun r _ => by rw [average_const_mul, average_labels hij]

/-- The windows of one group with their multiplicities. -/
def pile (h : A → I → ℝ) (k : A → ℕ) : Multiset (I → ℝ) := ∑ a, k a • {h a}

omit [Fintype I] in
theorem prod_pile (h : A → I → ℝ) (k : A → ℕ) (φ : (I → ℝ) → ℂ) :
    ((pile h k).map φ).prod = ∏ a, φ (h a) ^ k a := by
  have he : (∑ a, k a • ({h a} : Multiset (I → ℝ))).map φ = ∑ a, k a • ({φ (h a)} : Multiset ℂ) :=
    (map_sum (Multiset.mapAddMonoidHom φ) (fun a => k a • ({h a} : Multiset (I → ℝ)))
      Finset.univ).trans (Finset.sum_congr rfl fun a _ => (Multiset.map_nsmul φ (k a) {h a}).trans
        (by rw [Multiset.map_singleton]))
  rw [pile, he, Multiset.prod_sum]
  simp only [Multiset.prod_nsmul, Multiset.prod_singleton]

theorem prod_leg (f : A → I → ℝ) (g : B → I → ℝ) (k : A ⊕ B → ℕ) (σ : I → Spin N) :
    ∏ c, leg i j f g c σ ^ k c =
      labels i j (pile f fun a => k (.inl a)) (pile g fun b => k (.inr b)) σ := by
  rw [labels, prod_pile, prod_pile, Fintype.prod_sum_type]
  rfl

/-- The coefficient of the monomial with the exponents `k`. -/
def weightOf (u v : E → I) (J : E → ℝ) (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ) (n : ℕ)
    (k : A ⊕ B → ℕ) : ℝ :=
  (∏ c, (n.choose (k c) : ℝ) / n ^ k c) *
    table u v J i j (pile f fun a => k (.inl a)) (pile g fun b => k (.inr b))

omit [Fintype I] in
theorem pile_nonneg {h : A → I → ℝ} (hh : ∀ a, 0 ≤ h a) (k : A → ℕ) : ∀ q ∈ pile h k, 0 ≤ q := by
  intro q hq
  obtain ⟨a, _, ha⟩ := Multiset.mem_sum.mp hq
  exact (Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul ha)) ▸ hh a

theorem weightOf_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    (n : ℕ) (k : A ⊕ B → ℕ) : 0 ≤ weightOf u v J i j f g n k :=
  mul_nonneg (Finset.prod_nonneg fun c _ => by positivity)
    (table_nonneg hij hJ (pile_nonneg hf _) (pile_nonneg hg _))

/-- The truncation is a polynomial with nonnegative coefficients. -/
theorem joint_expand [DecidableEq A] [DecidableEq B] (hij : i ≠ j) (f : A → I → ℝ)
    (g : B → I → ℝ) (n : ℕ) (w : A ⊕ B → ℂ) :
    joint u v J i j f g n w = ∑ k ∈ Fintype.piFinset fun _ : A ⊕ B => Finset.range (n + 1),
      (weightOf u v J i j f g n k : ℂ) * ∏ c, w c ^ k c := by
  have he (σ : I → Spin N) : ∏ c, (1 + w c / n * leg i j f g c σ) ^ n =
      ∑ k ∈ Fintype.piFinset fun _ : A ⊕ B => Finset.range (n + 1),
        ((∏ c, (n.choose (k c) : ℂ) / n ^ k c) * ∏ c, w c ^ k c) *
          labels i j (pile f fun a => k (.inl a)) (pile g fun b => k (.inr b)) σ := by
    have h1 (c : A ⊕ B) : (1 + w c / n * leg i j f g c σ) ^ n = ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℂ) / n ^ m * w c ^ m * leg i j f g c σ ^ m := by
      rw [add_comm, add_pow]
      exact Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_pow, div_pow]; ring
    simp only [h1]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_leg]
  simp only [joint, he]
  rw [average_sum (F := fun (k : A ⊕ B → ℕ) σ => ((∏ c, (n.choose (k c) : ℂ) / n ^ k c) *
    ∏ c, w c ^ k c) * labels i j (pile f fun a => k (.inl a)) (pile g fun b => k (.inr b)) σ) _
      fun k _ => continuous_const.mul (continuous_labels i j _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [average_const_mul, average_labels hij, weightOf]
  push_cast
  ring

/-- The causal direction of a label. -/
def arrow (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ) (c : A ⊕ B) : Axis I N → ℝ :=
  c.elim (fun a => ray i j 1 (f a)) fun b => ray i j (-1) (g b)

/-- The truncation is bounded below in the open right half planes. -/
theorem joint_bound (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    (n : ℕ) {w : A ⊕ B → ℂ} (hw : ∀ c, 0 < (w c).re) :
    ∏ c, ((w c).re / ‖w c‖) ^ n ≤ ‖joint u v J i j f g n w‖ := by
  have hZ := LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)
  have hle (c : A ⊕ B) : (w c).re / ‖w c‖ ≤ 1 :=
    div_le_one_of_le₀ (Complex.re_le_norm _) (norm_nonneg _)
  rcases isEmpty_or_nonempty I with hI | hI
  · have h0 (c : A ⊕ B) (σ : I → Spin N) : leg i j f g c σ = 0 := by
      rcases c with c | c <;> simp [leg, value]
    have h1 : joint u v J i j f g n w = 1 := by
      have h := average_labels (u := u) (v := v) (J := J) hij 0 0
      have hl : labels (N := N) (I := I) i j 0 0 = fun _ => 1 := funext fun σ => by simp [labels]
      simp only [joint, h0, mul_zero, add_zero, one_pow, Finset.prod_const_one]
      rw [← hl, h]
      simp [labels, table, LayerBridge.Capacity.mean_const
        (continuous_exchange (u := u) (v := v) (J := J) N)]
    rw [h1, norm_one]
    exact Finset.prod_le_one₀ (fun c _ => pow_nonneg (div_nonneg (hw c).le (norm_nonneg _)) n)
      fun c _ => pow_le_one₀ (div_nonneg (hw c).le (norm_nonneg _)) (hle c)
  let l : List (ℂ × (Axis I N → ℝ)) := Finset.univ.toList.flatMap fun c =>
    List.replicate n (Complex.I * (w c / n), arrow i j f g c)
  have hprod {S : Type} [CommMonoid S] (φ : ℂ × (Axis I N → ℝ) → S) : (l.map φ).prod =
      ∏ c, φ (Complex.I * (w c / n), arrow i j f g c) ^ n := by
    have h (L : List (A ⊕ B)) : ((L.flatMap fun c =>
        List.replicate n (Complex.I * (w c / n), arrow i j f g c)).map φ).prod =
          (L.map fun c => φ (Complex.I * (w c / n), arrow i j f g c) ^ n).prod := by
      induction L with
      | nil => rfl
      | cons c L ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih,
          List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons]
    exact (h _).trans (Finset.prod_map_toList _ _)
  have hs (c : A ⊕ B) (σ : I → Spin N) :
      signal i (arrow i j f g c) σ = -Complex.I * leg i j f g c σ := by
    rcases c with a | b
    · exact signal_plus hij (f a) σ
    · exact signal_minus hij (g b) σ
  have hr (σ : I → Spin N) : reading i l σ = ∏ c, (1 + w c / n * leg i j f g c σ) ^ n := by
    rw [reading, hprod]
    refine Finset.prod_congr rfl fun c _ => congrArg (· ^ n) ?_
    rw [hs]
    linear_combination -(w c / n * leg i j f g c σ) * Complex.I_sq
  have hb := reading_causal (admits_exchange i u v hJ) (l := l) fun p hp => by
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hp
    obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hc
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨?_, ?_⟩
    · rw [Complex.I_mul_im, Complex.div_natCast_re]
      exact div_pos (hw c) hn'
    · rcases c with a | b
      · exact ray_causal hij (hf a) (by simp)
      · exact ray_causal hij (hg b) (by simp)
  rw [hprod] at hb
  have hk (c : A ⊕ B) : ((Complex.I * (w c / n)).im / ‖Complex.I * (w c / n)‖) ^ n =
      ((w c).re / ‖w c‖) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Complex.I_mul_im, Complex.div_natCast_re, norm_mul, Complex.norm_I, one_mul, norm_div,
      Complex.norm_natCast, div_div_div_cancel_right₀ hn']
  simp only [hk, hr] at hb
  rw [joint, average, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, le_div_iff₀ hZ]
  exact hb

/-- The truncation has no zero in the open right half planes. -/
theorem joint_ne_zero (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    (n : ℕ) {w : A ⊕ B → ℂ} (hw : ∀ c, 0 < (w c).re) : joint u v J i j f g n w ≠ 0 :=
  norm_pos_iff.mp ((Finset.prod_pos fun c _ => pow_pos (div_pos (hw c) (norm_pos_iff.mpr
    fun h => by have := hw c; simp [h] at this)) n).trans_le (joint_bound hij hJ hf hg n hw))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
