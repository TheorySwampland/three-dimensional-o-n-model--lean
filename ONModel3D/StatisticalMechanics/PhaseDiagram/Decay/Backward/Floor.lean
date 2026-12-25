module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Settle

/-! Independence of most pairs of double labels on a still interval, if the second charge is
not small against the square of the ordinary two-point function. A further label at most
sites of the inner shell is free up to a small absolute error, and the curvature in this
label does not grow when other labels are added, replica/coefficient.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Filter MeasureTheory Finset
open Duration (Window unit unit_nonneg arm push_nonneg windowed)
open Combine (IsShell Still)
open Tensor (point)
open Threshold (BoundaryState)
open Decay.Graph.State (mass two image mass_limit)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W f : Window} {P : Multiset Window} {a b C : ℝ}

theorem mass_zero (W : Window) : mass i j ν W 0 = 1 := by
  simp [mass, windowed, Duration.spread]

theorem mass_one (f W : Window) : mass i j ν W {f} = two i j ν f W := by
  simp [mass, two]

/-- The curvature in one label does not grow when other labels are added. -/
theorem bend_le (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hP : ∀ g ∈ P, 0 ≤ g) (hm : 0 < mass i j ν W P) :
    (mass i j ν W (f ::ₘ P) / mass i j ν W P) ^ 2 -
        mass i j ν W (f ::ₘ f ::ₘ P) / mass i j ν W P ≤
      two i j ν f W ^ 2 - mass i j ν W {f, f} := by
  rcases Multiset.empty_or_exists_mem P with rfl | ⟨g₀, hg₀⟩
  · rw [mass_zero, div_one, div_one]
    exact (congrArg (fun x => x ^ 2 - mass i j ν W {f, f}) (mass_one f W)).le
  have hcard : 0 < P.card := Multiset.card_pos_iff_exists_mem.mpr ⟨g₀, hg₀⟩
  have l1 := mass_limit (i := i) (j := j) h W ({f} : Multiset Window)
  have l2 := mass_limit (i := i) (j := j) h W ({f, f} : Multiset Window)
  have l0 := mass_limit (i := i) (j := j) h W 0
  have l3 := mass_limit (i := i) (j := j) h W P
  have l4 := mass_limit (i := i) (j := j) h W (f ::ₘ P)
  have l5 := mass_limit (i := i) (j := j) h W (f ::ₘ f ::ₘ P)
  rw [mass_zero] at l0
  rw [mass_one] at l1
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.insert_eq_cons,
    Multiset.map_zero] at l0 l1 l2 l4 l5
  have r1 := ((l1.div l0 one_ne_zero).pow 2).sub (l2.div l0 one_ne_zero)
  have r2 := ((l4.div l3 hm.ne').pow 2).sub (l5.div l3 hm.ne')
  rw [div_one, div_one] at r1
  refine le_of_tendsto_of_tendsto r2 r1 ((l3.eventually (lt_mem_nhds hm)).mono fun n hn => ?_)
  have hs := (Decay.Graph.Row.slope_base (f := image n f) (Q := 0) hij (fun _ => h.pos.le)
    (push_nonneg _ hW) (push_nonneg _ hf) (by simp) (P := P.map (image n)) (fun g hg => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hg
      exact push_nonneg _ (hP w hw)) (by rwa [add_zero])).2
  rw [add_zero] at hs
  have h1 := (sq_nonneg _).trans hs
  rw [Multiset.card_map] at h1
  have h2 := nonneg_of_mul_nonneg_right h1 (Nat.cast_pos.mpr hcard)
  exact sub_nonneg.mp h2

theorem mass_heap (S : Finset Site) (P : Multiset Window) :
    mass i j ν W (heap S ::ₘ P) = ∑ y ∈ S, mass i j ν W (unit y ::ₘ P) := by
  rw [← massMap_apply, heap, map_sum]
  exact sum_congr rfl fun y _ => massMap_apply _ _ _

/-- The number of bad pairs of inner sites, if the double marks have a positive lower bound. -/
theorem pairs_of_lower (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (ha : 0 < a) (hab : a < b) {ρ : ℝ} (hρ : 0 < ρ) {n₁ : ℕ}
    (hs : ∀ n ≥ n₁, ∀ w, IsShell i j ν (a / 2) (2 * b) (2 * C) (2 ^ n) w → ρ ≤ arm i j ν w 2)
    {δ : ℝ} (hδ : 0 < δ) : ∃ κ : ℝ, 0 < κ ∧ ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M,
      Still i j ν κ m n → ∀ w, IsShell i j ν a b C (2 ^ n) w →
        ((open Classical in (shell a b (2 ^ m) ×ˢ shell a b (2 ^ m)).filter fun p =>
          mass i j ν w {unit p.1, unit p.1, unit p.2, unit p.2} <
            (1 - δ) * (mass i j ν w {unit p.1, unit p.1} *
              mass i j ν w {unit p.2, unit p.2})).card : ℝ) ≤
                δ * (((2 ^ m : ℕ) : ℝ) ^ 3) ^ 2 := by
  have hb : 0 < b := ha.trans hab
  have hn := Frame.newtonian hN h hij hq
  obtain ⟨_, H, _, hH, hsize⟩ := shell_size h hij hn ha hab
  obtain ⟨m₁, hsize⟩ := eventually_atTop.mp hsize
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  set r := min ρ 1 / 4 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set t := d * r / 8 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have : d * r ≤ 1 * (1 / 4) := mul_le_mul hd1 hr1 hr0.le zero_le_one
    linarith
  set l := d / (H + 1) with hl
  have hl0 : 0 < l := by positivity
  let η := min (min (a / 2) b) (t / 4)
  have hη : 0 < η := lt_min (lt_min (half_pos ha) hb) (by positivity)
  have hηt : η ≤ t / 4 := min_le_right _ _
  obtain ⟨M₂, m₂, hresp⟩ := response_close h hij hn b C ha b hη
  obtain ⟨κ, hκ, M₃, m₃, hdef⟩ := heap_defect hN h hij hq ha b C (τ := (t / 4 * l) ^ 2 / 2)
    (by positivity)
  refine ⟨κ, hκ, max M₂ M₃, max (max m₁ m₂) (max m₃ n₁), fun m hm n hmn hst w hw => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨-, hcard, -⟩ := hsize m hm.1.1
  have hresp := hresp m hm.1.2 n (by omega) w hw
  have hdef := hdef m hm.2.1 n (by omega) hst w hw
  set v : ℝ := ((2 ^ m : ℕ) : ℝ) ^ 3
  have hv : 0 < v := by positivity
  set B := shell a b (2 ^ m)
  have hB {y : Site} (hy : y ∈ B) : |two i j ν (unit y) w - 1| ≤ t / 4 ∧
      ‖point (2 ^ n) y‖ ≤ min (a / 2) b := by
    obtain ⟨h1, h2⟩ := hresp y ((mem_shell (by positivity)).mp hy).2
    exact ⟨h1.trans hηt, h2.trans (min_le_left _ _)⟩
  have hpole {y : Site} (hy : y ∈ B) : r ≤ mass i j ν w {unit y, unit y} := by
    refine pole_lower (q := min ρ 1) h hw (hB hy).2 ?_ (by positivity) fun w' hw' =>
      (min_le_left _ _).trans (hs n (by omega) w' hw')
    have := (abs_le.mp (hB hy).1).1
    linarith
  classical
  let P (y : Site) : Multiset Window := {unit y, unit y}
  have hP (y : Site) : ∀ g ∈ P y, (0 : Window) ≤ g := fun g hg => by
    simp only [P, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> exact unit_nonneg _
  let T (y' : Site) := B.filter fun y => mass i j ν w (unit y ::ₘ P y') < (1 - t) * mass i j ν w (P y')
  -- few sites lose a label
  have few (y' : Site) (hy' : y' ∈ B) : ((T y').card : ℝ) ≤ l * v := by
    by_contra! hc
    have hm0 : 0 < mass i j ν w (P y') := hr0.trans_le (hpole hy')
    have hT : (0 : ℝ) < (T y').card := (mul_pos hl0 hv).trans hc
    have h1 := heap_free (S := T y') (e := t / 4) h hij hw.nonneg (by positivity) 2
      (fun y hy => by
        have := (abs_le.mp (hB (mem_filter.mp hy).1).1).1
        linarith) (by
        have h2 := hdef (T y') ((filter_subset _ _).trans (filter_subset _ _))
        calc _ ≤ ((2 : ℕ) : ℝ) * ((t / 4 * l) ^ 2 / 2 * v ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
          _ = (t / 4 * (l * v)) ^ 2 := by push_cast; ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hc.le (by positivity)) 2) (P y') (hP y') (by simp [P])
    rw [mass_heap] at h1
    have h3 : ∑ y ∈ T y', mass i j ν w (unit y ::ₘ P y') ≤
        (T y').card * ((1 - t) * mass i j ν w (P y')) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy => (mem_filter.mp hy).2.le
    have h4 := h1.trans h3
    have h5 : 0 < t / 2 * ((T y').card * mass i j ν w (P y')) := by positivity
    linarith
  -- the other pairs are independent
  have good (y y' : Site) (hy : y ∈ B) (hy' : y' ∈ B) (hn : y ∉ T y') :
      (1 - δ) * (mass i j ν w {unit y, unit y} * mass i j ν w {unit y', unit y'}) ≤
        mass i j ν w {unit y, unit y, unit y', unit y'} := by
    have hm0 : 0 < mass i j ν w (P y') := hr0.trans_le (hpole hy')
    have h1 : 1 - t ≤ mass i j ν w (unit y ::ₘ P y') / mass i j ν w (P y') := by
      rw [le_div_iff₀ hm0]
      by_contra! hc
      exact hn (mem_filter.mpr ⟨hy, hc⟩)
    have h2 := bend_le (P := P y') h hij hw.nonneg (unit_nonneg y) (hP y') hm0
    have h3 := pow_le_pow_left₀ (by linarith) h1 2
    have h4 := (abs_le.mp (hB hy).1)
    have h5 : two i j ν (unit y) w ^ 2 ≤ (1 + t / 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h6 := hpole hy
    have h7 : d * r ≤ d * mass i j ν w {unit y, unit y} := mul_le_mul_of_nonneg_left h6 hd0.le
    have h8 : (1 - d) * mass i j ν w {unit y, unit y} ≤
        mass i j ν w (unit y ::ₘ unit y ::ₘ P y') / mass i j ν w (P y') := by
      nlinarith
    rw [le_div_iff₀ hm0] at h8
    refine le_trans ?_ h8
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hr0.le.trans h6)) hm0.le
    linarith [min_le_left δ 1]
  calc _ ≤ ((B.sigma fun y' => T y').card : ℝ) := by
        refine Nat.cast_le.mpr (card_le_card_of_injOn (fun p => ⟨p.2, p.1⟩) (fun p hp => ?_)
          fun p _ q _ hpq => ?_)
        · obtain ⟨h1, h2⟩ := mem_filter.mp hp
          obtain ⟨h3, h4⟩ := mem_product.mp h1
          refine mem_coe.mpr (mem_sigma.mpr ⟨h4, ?_⟩)
          by_contra hn
          exact (good p.1 p.2 h3 h4 hn).not_gt h2
        · simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
          exact Prod.ext hpq.2 hpq.1
    _ = ∑ y' ∈ B, ((T y').card : ℝ) := by rw [card_sigma, Nat.cast_sum]
    _ ≤ B.card * (l * v) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ few
    _ ≤ (H * v) * (l * v) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ d * v ^ 2 := by
        have h1 : H * l ≤ d := by
          rw [hl, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        calc _ = H * l * v ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
