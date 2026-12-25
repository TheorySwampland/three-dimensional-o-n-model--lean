module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Smear

/-! The double mark at most inner sites in the presence of two, three or four arms,
replica/reserve.md (1) up to a constant, from the independence of most pairs of double
labels, `Pairs`, and the size of the second arm mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Filter MeasureTheory Finset
open Duration (Window unit unit_nonneg arm)
open Combine (IsShell Still)
open Tensor (point)
open Threshold (BoundaryState)
open Decay.Graph.State (mass two)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {B S : Finset Site} {a b C : ℝ}

theorem mass_arms (W : Window) (k : ℕ) :
    mass i j ν W (Multiset.replicate k (unit 0)) = arm i j ν W k := by
  simp [mass, arm, Duration.row]

/-- Most sites of a set keep one half of the mass with one further label. -/
theorem exists_half (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) {P : Multiset Window}
    (hP : ∀ g ∈ P, 0 ≤ g) (hm : 0 < mass i j ν W P)
    (hr : ∀ y ∈ B, two i j ν (unit y) W ≤ 1 + 1 / 20000)
    (hs : (1 - 1 / 20000) * B.card * mass i j ν W P ≤ mass i j ν W (heap B ::ₘ P)) :
    ∃ S ⊆ B, (B.card : ℝ) / 2 ≤ S.card ∧
      ∀ y ∈ S, 1 / 2 * mass i j ν W P ≤ mass i j ν W (unit y ::ₘ P) := by
  classical
  let S := B.filter fun y => 1 / 2 * mass i j ν W P ≤ mass i j ν W (unit y ::ₘ P)
  refine ⟨S, filter_subset _ _, ?_, fun y hy => (mem_filter.mp hy).2⟩
  have h1 : mass i j ν W (heap B ::ₘ P) = ∑ y ∈ B, mass i j ν W (unit y ::ₘ P) := by
    rw [← massMap_apply, heap, map_sum]
    exact sum_congr rfl fun y _ => massMap_apply _ _ _
  have h2 : ∑ y ∈ S, mass i j ν W (unit y ::ₘ P) ≤ S.card * ((1 + 1 / 20000) * mass i j ν W P) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy => (mass_cons_le h hij hW (unit_nonneg y) hP).trans
      (mul_le_mul_of_nonneg_right (hr y (mem_filter.mp hy).1) hm.le)
  have h3 : ∑ y ∈ B.filter fun y => ¬1 / 2 * mass i j ν W P ≤ mass i j ν W (unit y ::ₘ P),
      mass i j ν W (unit y ::ₘ P) ≤ (B.filter fun y => ¬1 / 2 * mass i j ν W P ≤
        mass i j ν W (unit y ::ₘ P)).card * (1 / 2 * mass i j ν W P) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy => (not_le.mp (mem_filter.mp hy).2).le
  have h4 : (S.card : ℝ) + (B.filter fun y => ¬1 / 2 * mass i j ν W P ≤
      mass i j ν W (unit y ::ₘ P)).card = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B) fun y =>
      1 / 2 * mass i j ν W P ≤ mass i j ν W (unit y ::ₘ P)
  rw [h1, ← sum_filter_add_sum_filter_not B fun y =>
    1 / 2 * mass i j ν W P ≤ mass i j ν W (unit y ::ₘ P)] at hs
  set t : ℝ := ((B.filter fun y => ¬1 / 2 * mass i j ν W P ≤ mass i j ν W (unit y ::ₘ P)).card : ℝ)
  have h5 : (1 - 1 / 20000) * (B.card : ℝ) * mass i j ν W P ≤
      (S.card * (1 + 1 / 20000) + t * (1 / 2)) * mass i j ν W P := by
    refine hs.trans ((add_le_add h2 h3).trans_eq (by ring))
  have h6 := le_of_mul_le_mul_right h5 hm
  have h7 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  linarith

/-- Most pairs are independent on every large set of inner sites. -/
theorem pair_sum {T : Finset Site} (hS : S ⊆ T) (hq : ∀ y ∈ S, 0 < pole i j ν W y)
    (h0 : ∀ y y', 0 ≤ mass i j ν W {unit y, unit y, unit y', unit y'}) {d v : ℝ}
    (hd : d ≤ 1 / 40000) (hp : ((open Classical in (T ×ˢ T).filter fun p =>
      mass i j ν W {unit p.1, unit p.1, unit p.2, unit p.2} <
        (1 - d) * (mass i j ν W {unit p.1, unit p.1} * mass i j ν W {unit p.2, unit p.2})).card : ℝ) ≤
          d * v ^ 2) (hv : d * v ^ 2 ≤ 1 / 40000 * (S.card : ℝ) ^ 2) :
    (1 - 1 / 20000) * (S.card : ℝ) ^ 2 ≤ ∑ y ∈ S, ∑ y' ∈ S,
      (pole i j ν W y)⁻¹ * (pole i j ν W y')⁻¹ * mass i j ν W {unit y, unit y, unit y', unit y'} := by
  classical
  let bad (p : Site × Site) : Prop := mass i j ν W {unit p.1, unit p.1, unit p.2, unit p.2} <
    (1 - d) * (mass i j ν W {unit p.1, unit p.1} * mass i j ν W {unit p.2, unit p.2})
  let F (p : Site × Site) : ℝ := (pole i j ν W p.1)⁻¹ * (pole i j ν W p.2)⁻¹ *
    mass i j ν W {unit p.1, unit p.1, unit p.2, unit p.2}
  have h1 : (((S ×ˢ S).filter bad).card : ℝ) ≤ d * v ^ 2 := by
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product hS hS)))).trans
      (le_trans (le_of_eq ?_) hp)
    congr!
  have h2 : ((S ×ˢ S).filter bad).card + (((S ×ˢ S).filter fun p => ¬bad p).card : ℝ) =
      (S.card : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast (card_filter_add_card_filter_not (s := S ×ˢ S) bad).trans (card_product S S)
  have h3 : (((S ×ˢ S).filter fun p => ¬bad p).card : ℝ) * (1 - d) ≤ ∑ p ∈ S ×ˢ S, F p := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ F _ fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun p hp _ => ?_)
    · obtain ⟨hp, hn⟩ := mem_filter.mp hp
      obtain ⟨h4, h5⟩ := mem_product.mp hp
      have h6 := hq _ h4
      have h7 := hq _ h5
      have h8 := not_lt.mp hn
      change (1 - d) * (pole i j ν W p.1 * pole i j ν W p.2) ≤ _ at h8
      simp only [F]
      rw [← mul_inv, inv_mul_eq_div, le_div_iff₀ (mul_pos h6 h7)]
      exact h8
    · obtain ⟨h4, h5⟩ := mem_product.mp hp
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hq _ h4).le) (inv_nonneg.mpr (hq _ h5).le)) (h0 _ _)
  rw [← sum_product (s := S) (t := S) (f := F)]
  refine le_trans ?_ h3
  have h4 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
  nlinarith

/-- The double mark from independent pairs. The precision `d` of the pairs only depends on the
part `ε` of the bad sites, and the bound `δ` of the change of the second charge is any. -/
theorem marked_core (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
    (ha : 0 < a) (hb : 0 < b) (C : ℝ) {θ : ℝ} (hθ : 0 < θ) {I : ℕ → Finset Site}
    (hI : Patch i j ν a b I) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, Within i j ν δ (IsPairs i j ν a b C d) →
      Within i j ν δ (IsSecond i j ν (a / 2) (2 * b) (2 * C) θ) →
        Within i j ν δ (IsMarked i j ν a b C (θ / 16) ε I) := by
  obtain ⟨s, _, hs0, -, hI⟩ := hI
  obtain ⟨m₁, hI⟩ := eventually_atTop.mp hI
  let e : ℝ := 1 / 40000
  let l : ℝ := ε * s / 2
  have hl : 0 < l := by positivity
  let η := min (min (a / 2) b) e
  have hη : 0 < η := lt_min (lt_min (half_pos ha) hb) (by norm_num [e])
  obtain ⟨M₂, m₂, hr⟩ := response_close h hij (Frame.newtonian hN h hij hq) b C ha b hη
  obtain ⟨κ, hκ, M₃, m₃, hd⟩ := heap_defect hN h hij hq ha b C (τ := (e * l) ^ 2 / 103)
    (by positivity)
  let d := min e (e * l ^ 2)
  have hd0 : 0 < d := lt_min (by norm_num [e]) (by positivity)
  refine ⟨d, hd0, fun δ hp hs => ?_⟩
  obtain ⟨κ', hκ', M₄, m₄, hpair⟩ := hp.and hs
  refine ⟨min κ κ', lt_min hκ hκ', max (max M₂ M₃) M₄, max (max m₁ m₂) (max m₃ m₄),
    fun m hm n hn hst hu w hw k hk => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨hIs, hIc, -⟩ := hI m hm.1.1
  obtain ⟨hpair, hsec⟩ := hpair m hm.2.2 n (by omega) (hst.mono (min_le_right _ _) le_rfl) hu
  have hr := hr m hm.1.2 n (by omega) w hw
  have hd := hd m hm.2.1 n (by omega) (hst.mono (min_le_left _ _) le_rfl) w hw
  set v : ℝ := ((2 ^ m : ℕ) : ℝ) ^ 3
  have hv : 0 < v := by positivity
  set c := Ratio.relative i j ν m
  have hc : 0 < c := div_pos (Growth.double_pos h hij _)
    (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _))
  obtain ⟨hk2, hk4⟩ := mem_Icc.mp hk
  have hA : 0 < arm i j ν w k := arm_pos h hij hw (by omega)
  classical
  by_contra hcon
  let T := (I m).filter fun y => twice i j ν w k y < θ / 16 * c * arm i j ν w k
  have hT : ε * (I m).card < T.card := by
    refine lt_of_lt_of_eq (not_le.mp hcon) ?_
    simp only [T]
  have hTl : 2 * (l * v) ≤ T.card := by
    refine le_trans ?_ hT.le
    have := mul_le_mul_of_nonneg_left hIc hε.le
    simp only [l]
    linarith
  have hsh {y : Site} (hy : y ∈ I m) : ‖point (2 ^ m) y‖ ≤ b := ((mem_shell (by positivity)).mp (hIs hy)).2
  have hlow {y : Site} (hy : y ∈ I m) : 1 - e ≤ two i j ν (unit y) w := by
    have h1 := (abs_le.mp (hr y (hsh hy)).1).1
    have h2 : η ≤ e := min_le_right _ _
    change -η ≤ two i j ν (unit y) w - 1 at h1
    linarith
  have hupp {y : Site} (hy : y ∈ I m) : two i j ν (unit y) w ≤ 1 + 1 / 20000 := by
    have h1 := (abs_le.mp (hr y (hsh hy)).1).2
    have h2 : η ≤ e := min_le_right _ _
    have h3 : e ≤ 1 / 20000 := by norm_num [e]
    change two i j ν (unit y) w - 1 ≤ η at h1
    exact sub_le_iff_le_add'.mp (h1.trans (h2.trans h3))
  -- averaged labels are free on every large subset
  have free (S : Finset Site) (hS : S ⊆ I m) (hSl : l * v ≤ S.card) (Q : Multiset Window)
      (hQ : ∀ g ∈ Q, 0 ≤ g) (hQc : Q.card ≤ 103) :
      (1 - 1 / 20000) * S.card * mass i j ν w Q ≤ mass i j ν w (heap S ::ₘ Q) := by
    have h1 := hd S (hS.trans (hIs.trans (filter_subset _ _)))
    have h2 := heap_free (e := e) h hij hw.nonneg (by norm_num [e]) 103 (fun y hy => hlow (hS hy))
      (by
        calc _ ≤ ((103 : ℕ) : ℝ) * ((e * l) ^ 2 / 103 * v ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (e * (l * v)) ^ 2 := by push_cast; ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hSl (by norm_num [e])) 2) Q hQ hQc
    refine le_trans (le_of_eq ?_) h2
    norm_num [e]
  have hP : ∀ g ∈ Multiset.replicate k (unit 0), (0 : Window) ≤ g :=
    fun g hg => Multiset.eq_of_mem_replicate hg ▸ unit_nonneg 0
  have hPm : 0 < mass i j ν w (Multiset.replicate k (unit 0)) := by rwa [mass_arms]
  have hTI : T ⊆ I m := filter_subset _ _
  obtain ⟨S, hST, hSc, hhalf⟩ := exists_half h hij hw.nonneg hP hPm (fun y hy => hupp (hTI hy))
    (free T hTI (by nlinarith [mul_pos hl hv]) _ hP (by rw [Multiset.card_replicate]; omega))
  have hSI := hST.trans hTI
  have hSl : l * v ≤ S.card := by linarith
  have hS0 : (0 : ℝ) < S.card := lt_of_lt_of_le (mul_pos hl hv) hSl
  have hpole {y : Site} (hy : y ∈ I m) : θ * c / 4 ≤ pole i j ν w y :=
    pole_lower h hw ((hr y (hsh hy)).2.trans (min_le_left _ _))
      (le_trans (by norm_num [e]) (hlow hy)) (mul_pos hθ hc).le hsec
  have hq0 : ∀ y ∈ S, 0 < pole i j ν w y := fun y hy =>
    lt_of_lt_of_le (by positivity) (hpole (hSI hy))
  refine freeze (P := Multiset.replicate k (unit 0)) h hij hw.nonneg hP
    (by rw [Multiset.card_replicate]; exact hk4) hPm (card_pos.mp (Nat.cast_pos.mp hS0)) hq0
      (fun y hy => ⟨le_trans (by norm_num [e]) (hlow (hSI hy)), hupp (hSI hy)⟩) (fun y hy => ?_)
        (free S hSI hSl) (pair_sum (d := d) (v := v) (hSI.trans hIs) hq0 (fun y y' => ?_)
          (min_le_left _ _) (hpair w hw) ?_)
  · have h1 := (mem_filter.mp (hST hy)).2
    have h2 := hhalf y hy
    have h3 := hpole (hSI hy)
    rw [mass_arms] at h2
    have h4 : 0 ≤ mass i j ν w (unit y ::ₘ Multiset.replicate k (unit 0)) := le_trans (by positivity) h2
    calc _ ≤ θ / 16 * c * arm i j ν w k := h1.le
      _ = 1 / 2 * (θ * c / 4) * (1 / 2 * arm i j ν w k) := by ring
      _ ≤ 1 / 2 * pole i j ν w y * mass i j ν w (unit y ::ₘ Multiset.replicate k (unit 0)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h2 (by positivity)
            (mul_nonneg (by norm_num) (hq0 y hy).le)
  · refine mass_nonneg h hij hw.nonneg fun g hg => ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact unit_nonneg _
  · calc d * v ^ 2 ≤ e * l ^ 2 * v ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg v)
      _ = e * (l * v) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hl hv).le hSl 2) (by norm_num [e])

/-- The double mark from independent pairs, for a fixed bound `δ`. -/
theorem marked_at (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
    (ha : 0 < a) (hb : 0 < b) {δ : ℝ} (hp : ∀ d : ℝ, 0 < d → Within i j ν δ (IsPairs i j ν a b C d))
    {θ : ℝ} (hθ : 0 < θ) (hs : Within i j ν δ (IsSecond i j ν (a / 2) (2 * b) (2 * C) θ))
    {I : ℕ → Finset Site} (hI : Patch i j ν a b I) {ε : ℝ} (hε : 0 < ε) :
    Within i j ν δ (IsMarked i j ν a b C (θ / 16) ε I) := by
  obtain ⟨d, hd, hm⟩ := marked_core hN h hij hq ha hb C hθ hI hε
  exact hm δ (hp d hd) hs

/-- The double mark from independent pairs. -/
theorem marked (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
    (ha : 0 < a) (hb : 0 < b) (hp : Pairs i j ν a b C) {θ : ℝ} (hθ : 0 < θ)
    (hs : Second i j ν (a / 2) (2 * b) (2 * C) θ) {I : ℕ → Finset Site} (hI : Patch i j ν a b I) :
    Marked i j ν a b C (θ / 16) I := by
  intro ε hε
  obtain ⟨d, hd, hm⟩ := marked_core hN h hij hq ha hb C hθ hI hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hp d hd
  obtain ⟨δ₂, hδ₂, h₂⟩ := hs
  have h₁' : Within i j ν δ₁ (IsPairs i j ν a b C d) := h₁
  have h₂' : Within i j ν δ₂ (IsSecond i j ν (a / 2) (2 * b) (2 * C) θ) := h₂
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, hm _ (h₁'.anti (min_le_left _ _)) (h₂'.anti (min_le_right _ _))⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
