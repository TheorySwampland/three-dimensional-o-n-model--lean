module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Mark
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Select
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateRow

/-! One comparison of the fourth arm masses at two scales, reconnect/backward.md (2), (3),
from the averaged double mark, the second arm mass, the second charge on the inner shell
and the six-label bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Filter MeasureTheory Finset
open Duration (Window windowed unit arm visit stay row two windowed_nonneg unit_nonneg)
open Ratio (relative)
open Combine (IsShell Still floor)
open Tensor (point)
open Threshold (BoundaryState)

variable {N : ℕ+} {i j l : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : Window} {a b C : ℝ}

theorem mem_shell {R : ℕ} (hR : 0 < R) {x : Site} :
    x ∈ shell a b R ↔ a ≤ ‖point R x‖ ∧ ‖point R x‖ ≤ b := by
  classical
  simp only [shell, mem_filter, and_iff_right_iff_imp]
  rintro ⟨-, h2⟩
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp ?_)
  have h3 := (PiLp.norm_apply_le (point R x) k).trans (h2.trans (Nat.le_ceil b))
  rw [point, Real.norm_eq_abs, abs_div, abs_of_pos hR', div_le_iff₀ hR'] at h3
  exact_mod_cast h3

/-- All arm masses of an outer window are positive. -/
theorem arm_pos (h : BoundaryState β ν) (hij : i ≠ j) {R : ℕ} (hW : IsShell i j ν a b C R W)
    {k : ℕ} (hk : 0 < k) : 0 < arm i j ν W k := by
  have h1 := hW.unit
  rw [Combine.two_origin h.stationary subset_rfl] at h1
  obtain ⟨x, -, hx⟩ : ∃ x ∈ W.support, 0 < W x * charge i j 1 ν x :=
    exists_lt_of_sum_lt (by rw [sum_const_zero, h1]; exact one_pos)
  have hc := Growth.charge_nonneg h hij 1 x
  have hw := hW.nonneg x
  have hw' : 0 < W x := pos_of_mul_pos_left hx hc
  have hc' : 0 < charge i j 1 ν x := pos_of_mul_pos_right hx hw
  refine lt_of_lt_of_le ?_ (Combine.single_le_arm h hij hW.nonneg k x)
  have := (pow_pos hc' (k ^ 2)).trans_le (Frame.charge_power_le h hij hk x)
  positivity

/-- One further label costs at most its response to the outer window. -/
theorem once_le (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) {k : ℕ}
    (hA : 0 < arm i j ν W k) (y : Site) : once i j ν W k y ≤ two i j ν (unit y) W * arm i j ν W k := by
  have he : Decay.Graph.State.mass i j ν W (Multiset.replicate k (unit 0)) = arm i j ν W k := by
    simp [Decay.Graph.State.mass, arm, row]
  have hm := (Decay.Graph.State.mass_error h hij hW (unit_nonneg y) (P := Multiset.replicate k (unit 0))
    (fun u hu => Multiset.eq_of_mem_replicate hu ▸ unit_nonneg 0) (by rwa [he])).1
  rw [he, div_le_iff₀ hA] at hm
  exact hm

/-- Most sites have a good double mark for two, three and four arms. -/
theorem exists_good {c : ℝ} {S : Finset Site} (hm : ∀ k ∈ Icc 2 4,
    ((open Classical in S.filter fun y => twice i j ν W k y < c * arm i j ν W k).card : ℝ) ≤
      1 / 6 * S.card) :
    ∃ G ⊆ S, (S.card : ℝ) / 2 ≤ G.card ∧
      ∀ y ∈ G, ∀ k ∈ Icc 2 4, c * arm i j ν W k ≤ twice i j ν W k y := by
  classical
  let bad (k : ℕ) := S.filter fun y => twice i j ν W k y < c * arm i j ν W k
  have hb (k : ℕ) (hk : k ∈ Icc 2 4) : ((bad k).card : ℝ) ≤ 1 / 6 * S.card := by
    refine le_trans (le_of_eq ?_) (hm k hk)
    congr!
  refine ⟨S \ (Icc 2 4).biUnion bad, sdiff_subset, ?_, fun y hy k hk => ?_⟩
  · have h1 : (((Icc 2 4).biUnion bad).card : ℝ) ≤ S.card / 2 := by
      have h2 : (((Icc 2 4).biUnion bad).card : ℝ) ≤ ∑ k ∈ Icc 2 4, ((bad k).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      refine h2.trans ((sum_le_sum hb).trans_eq ?_)
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
      push_cast
      ring
    have h3 := le_card_sdiff ((Icc 2 4).biUnion bad) S
    have h4 : (S.card : ℝ) ≤ (S \ (Icc 2 4).biUnion bad).card + ((Icc 2 4).biUnion bad).card := by
      exact_mod_cast (Nat.sub_le_iff_le_add.mp h3)
    linarith
  · obtain ⟨h1, h2⟩ := mem_sdiff.mp hy
    by_contra hn
    exact h2 (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨h1, not_le.mp hn⟩⟩)

/-- The size of the shell and the lower bound of the ordinary two-point function on it. -/
theorem shell_size (h : BoundaryState β ν) (hij : i ≠ j) (hn : Ratio.Far.Newtonian i j ν)
    (ha : 0 < a) (hab : a < b) : ∃ s H : ℝ, 0 < s ∧ 0 ≤ H ∧ ∀ᶠ m : ℕ in atTop,
      s * ((2 ^ m : ℕ) : ℝ) ^ 3 ≤ (shell a b (2 ^ m)).card ∧
      ((shell a b (2 ^ m)).card : ℝ) ≤ H * ((2 ^ m : ℕ) : ℝ) ^ 3 ∧
      ∀ y ∈ shell a b (2 ^ m), 1 / (2 * b) * axial i j ν (2 ^ m) ≤ charge i j 1 ν y := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨s, hs, hS⟩ := Combine.exists_card ha hab (Nat.le_ceil b)
  have ht : Tendsto (fun m : ℕ => 2 ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  refine ⟨s, 27 * (⌈b⌉₊ : ℝ) ^ 3, hs, by positivity, ?_⟩
  filter_upwards [ht.eventually hS, ht.eventually (hn a b (1 / (2 * b)) ha (by positivity))]
    with m hS hR
  have hm : 0 < 2 ^ m := by positivity
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · obtain ⟨S, -, h1, h2⟩ := hS
    exact h2.trans (Nat.cast_le.mpr (card_le_card fun x hx => (mem_shell hm).mpr (h1 x hx)))
  · classical
    have h1 : (shell a b (2 ^ m)).card ≤ (box (⌈b⌉₊ * 2 ^ m)).card := card_filter_le _ _
    rw [Product.card_box] at h1
    have h2 : 1 ≤ ⌈b⌉₊ * 2 ^ m := Nat.mul_pos (Nat.ceil_pos.mpr hb) hm
    have h3 : (2 * (⌈b⌉₊ * 2 ^ m) + 1) ^ 3 ≤ 27 * (⌈b⌉₊ ^ 3 * (2 ^ m) ^ 3) := by
      calc _ ≤ (3 * (⌈b⌉₊ * 2 ^ m)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = _ := by ring
    have h4 : ((shell a b (2 ^ m)).card : ℝ) ≤ ((27 * (⌈b⌉₊ ^ 3 * (2 ^ m) ^ 3) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (h1.trans h3)
    refine h4.trans_eq ?_
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := (mem_shell hm).mp hy
    have hg := Growth.axial_pos h hij (2 ^ m)
    have h3 := (abs_le.mp (hR y h1 h2)).1
    have h4 : 1 / b ≤ ‖point (2 ^ m) y‖⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (ha.trans_le h1) h2
    have h5 : 1 / b = 2 * (1 / (2 * b)) := by field_simp
    exact (le_div_iff₀ hg).mp (by linarith)

/-- The square of the second amplitude in terms of the charge ratio. -/
theorem double_relative (h : BoundaryState β ν) (hij : i ≠ j) (m : ℕ) :
    double i j ν (2 ^ m) ^ 2 = 2 * relative i j ν m ^ 2 * axial i j ν (2 ^ m) ^ 2 := by
  have hg := Growth.axial_pos h hij (2 ^ m)
  rw [relative, div_pow, mul_pow, Real.sq_sqrt two_pos.le]
  field_simp

/-- reconnect/backward.md (2), (3) from its four inputs, for a fixed bound `δ` of the change of
the second charge. -/
theorem inward_at (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hn : Ratio.Far.Newtonian i j ν) (ha : 0 < a) (hab : a < b) {I : ℕ → Finset Site}
    (hI : Patch i j ν a b I) :
    ∃ C₀, ∀ C, C₀ ≤ C → ∀ θ : ℝ, 0 < θ → ∀ δ : ℝ, Within i j ν δ (IsMarked i j ν a b C θ (1 / 6) I) →
      Within i j ν δ (IsSecond i j ν a b C θ) →
      (∃ ρ : ℝ, 1 < ρ ∧ ρ < 3 / 2 ∧ ∃ K : ℝ, Within i j ν δ (IsSix i j ν a b C ρ K)) →
      ∃ K : ℝ, 0 < K ∧ Within i j ν δ fun m n =>
        floor i j ν a b C m ≤ K * floor i j ν a b C n := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨l, hi, hj⟩ : ∃ l : Fin N, l ≠ i ∧ l ≠ j := by
    obtain ⟨l, hl⟩ := exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := univ)
      (by rw [card_pair hij, card_univ, Fintype.card_fin]; exact hN)
    simp only [mem_insert, mem_singleton, not_or] at hl
    exact ⟨l, hl.2.1, hl.2.2⟩
  obtain ⟨C₁, hC₁, hex⟩ := Combine.exists_shell h hij hn ha hab
  obtain ⟨_s₀, H₁, _hs₀, hH₁, hsize⟩ := shell_size h hij hn ha hab
  obtain ⟨s, e, hs, he, hI⟩ := hI
  refine ⟨max C₁ (8 * b / s), fun C hC θ hθ δ hD hA hK => ?_⟩
  obtain ⟨ρ, hρ, hρ', K, hK⟩ := hK
  obtain ⟨H₂, hH₂, hsum⟩ := ratio_sum (α := 2 * ρ) (by linarith) (by linarith)
  obtain ⟨M₁, n₁, hresp⟩ := response_le (C := C) h hij hn ha
  obtain ⟨κ, hκ, M, n₀, hpair⟩ := (hD.and hA).and hK
  obtain ⟨n₂, hlate⟩ := eventually_atTop.mp (hsize.and hI)
  have ht : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨n₃, hsh⟩ := eventually_atTop.mp (ht.eventually (hex C ((le_max_left _ _).trans hC)))
  let H := H₁ + H₂
  let e' := e / (4 * θ ^ 2)
  let K' := |K| / (8 * θ ^ 3)
  have he' : 0 < e' := by positivity
  have hK' : 0 ≤ K' := by positivity
  let G := cost e' K' H (s / 2) / (s / (8 * b))
  have hG : 0 ≤ G := div_nonneg (cost_nonneg he' hK' (add_nonneg hH₁ hH₂) (half_pos hs))
    (by positivity)
  refine ⟨G ^ 4 + 1, by positivity, κ, hκ, max M M₁, max (max n₀ n₁) (max n₂ n₃),
    fun m hm n hmn hst hu => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨⟨hD, hA⟩, hK⟩ := hpair m hm.1.1 n (by omega) hst hu
  obtain ⟨⟨_, size₂, low⟩, hIs, size₁, hL⟩ := hlate m hm.2.1
  have hg := Growth.axial_pos h hij (2 ^ m)
  have hc : 0 < relative i j ν m :=
    div_pos (Growth.double_pos h hij _) (mul_pos (Real.sqrt_pos.mpr two_pos) hg)
  have hv : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ 3 := by positivity
  have key (w : Window) (hw : IsShell i j ν a b C (2 ^ n) w) :
      floor i j ν a b C m ≤ (G ^ 4 + 1) * arm i j ν w 4 := by
    have hAp (k : ℕ) (hk : k ∈ Icc 2 4) : 0 < arm i j ν w k :=
      arm_pos h hij hw (by have := (mem_Icc.mp hk).1; omega)
    have hA4 := hAp 4 (by simp)
    obtain ⟨S, hS', hcard, hgood⟩ := exists_good (hD w hw)
    have hS := hS'.trans hIs
    have hB : Bounds i j ν w (2 * (θ * relative i j ν m)) (axial i j ν (2 ^ m))
        (((2 ^ m : ℕ) : ℝ) ^ 3) e' K' H (fun x y => ratio (2 ^ m) x y ^ (2 * ρ)) S := {
      nonneg := hw.nonneg
      ne := fun h0 => by
        have := hw.unit
        rw [h0, Ratio.two_sum h.stationary] at this
        simp at this
      c_pos := by positivity
      g_pos := hg
      v_pos := hv
      e_pos := he'
      K_nonneg := hK'
      H_nonneg := add_nonneg hH₁ hH₂
      arm_pos := hAp
      second := (mul_div_cancel_left₀ _ two_ne_zero).trans_le (hA w hw)
      good := fun y hy k hk => by
        rw [mul_div_cancel_left₀ _ two_ne_zero]
        exact hgood y hy k hk
      once_le := fun y hy => (once_le h hij hw.nonneg hA4 y).trans (mul_le_mul_of_nonneg_right
        (hresp m hm.1.2 n (by omega) w hw y ((mem_shell (by positivity)).mp (hS hy)).2) hA4.le)
      lower := fun y hy => by
        refine Eq.trans_le ?_ (hL y (hS' hy))
        rw [double_relative h hij]
        simp only [e']
        field_simp
        ring
      weight := fun x y => Real.rpow_nonneg (ratio_nonneg _ _ _) _
      six := fun x hx y hy => (hK w hw x (hS hx) y (hS hy)).trans (by
        have h1 := Real.rpow_nonneg (ratio_nonneg (2 ^ m) x y) (2 * ρ)
        have h2 : K' * (2 * (θ * relative i j ν m)) ^ 3 = |K| * relative i j ν m ^ 3 := by
          simp only [K']
          field_simp
          ring
        rw [h2]
        gcongr
        exact le_abs_self K)
      sum := fun y _ => (hsum m y S).trans (by
        rw [add_mul]
        exact add_le_add_left ((Nat.cast_le.mpr (card_le_card hS)).trans size₂) _)
      card := ((Nat.cast_le.mpr (card_le_card hS)).trans size₂).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hH₂) hv.le) }
    obtain ⟨T, hT, hTc, hvis⟩ := hB.select h hij hi hj (half_pos hs) (by linarith)
    have hZ : s / (8 * b) * (axial i j ν (2 ^ m) * ((2 ^ m : ℕ) : ℝ) ^ 3) ≤
        ∑ x ∈ T, charge i j 1 ν x := by
      calc _ = s / 2 * ((2 ^ m : ℕ) : ℝ) ^ 3 / 2 * (1 / (2 * b) * axial i j ν (2 ^ m)) := by
            field_simp
            ring
        _ ≤ T.card * (1 / (2 * b) * axial i j ν (2 ^ m)) :=
            mul_le_mul_of_nonneg_right hTc (by positivity)
        _ ≤ _ := by
            rw [← nsmul_eq_mul]
            exact card_nsmul_le_sum _ _ _ fun x hx => low x (hS (hT hx))
    have hZ0 : 0 < ∑ x ∈ T, charge i j 1 ν x := lt_of_lt_of_le (by positivity) hZ
    have hle := arm_flat_le h hij hw.nonneg hA4 (G := G) hZ0 (hvis.trans (by
      refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left hZ hG)
      simp only [G]
      field_simp))
    have hfl : IsShell i j ν a b C (2 ^ m) (flat ν i j T) := {
      nonneg := fun x => by
        rw [flat_apply]
        split_ifs
        exacts [(inv_pos.mpr hZ0).le, le_rfl]
      support := fun x hx => by
        rw [flat_apply] at hx
        exact (mem_shell (by positivity)).mp (hS (hT (by_contra fun hn => hx (ite_eq_right hn))))
      unit := by
        have hsub : (flat ν i j T).support ⊆ T := fun x hx => by
          rw [Finsupp.mem_support_iff, flat_apply] at hx
          exact by_contra fun hn => hx (ite_eq_right hn)
        rw [Combine.two_origin h.stationary hsub, ← inv_mul_cancel₀ hZ0.ne', mul_sum]
        exact sum_congr rfl fun x hx => by rw [flat_apply, ite_eq_left hx]
      height := fun x => by
        have h1 : (∑ x ∈ T, charge i j 1 ν x)⁻¹ ≤
            C / (((2 ^ m : ℕ) : ℝ) ^ 3 * axial i j ν (2 ^ m)) := by
          rw [inv_le_iff_one_le_mul₀ hZ0, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
          calc _ = 8 * b / s * (s / (8 * b) * (axial i j ν (2 ^ m) * ((2 ^ m : ℕ) : ℝ) ^ 3)) := by
                field_simp
            _ ≤ C * ∑ x ∈ T, charge i j 1 ν x := mul_le_mul ((le_max_right _ _).trans hC) hZ
                (by positivity) (le_trans (by positivity) ((le_max_right _ _).trans hC))
        rw [flat_apply]
        split_ifs
        exacts [h1, (inv_pos.mpr hZ0).le.trans h1] }
    refine (Combine.floor_le h hij hfl).trans (hle.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hA4.le
  have hp : 0 < G ^ 4 + 1 := by positivity
  rw [← div_le_iff₀' hp]
  refine le_csInf (Set.Nonempty.image _ (hsh n (by omega))) ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [div_le_iff₀' hp]
  exact key w hw

/-- reconnect/backward.md (2), (3) from its four inputs. -/
theorem inward (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hn : Ratio.Far.Newtonian i j ν) (ha : 0 < a) (hab : a < b) {I : ℕ → Finset Site}
    (hI : Patch i j ν a b I) :
    ∃ C₀, ∀ C, C₀ ≤ C → ∀ θ : ℝ, 0 < θ → Marked i j ν a b C θ I → Second i j ν a b C θ →
      SixLabel i j ν a b C → Combine.Inward i j ν a b C := by
  obtain ⟨C₀, hC₀⟩ := inward_at hN h hij hn ha hab hI
  refine ⟨C₀, fun C hC θ hθ hD hA hK => ?_⟩
  obtain ⟨ρ, hρ, hρ', K, hK⟩ := hK
  obtain ⟨δ, hδ, κ, hκ, M, n₀, hp⟩ := ((hD (1 / 6) (by norm_num)).and hA).and hK
  have part {Q : ℕ → ℕ → Prop} (hQ : ∀ m n, _ → Q m n) : Within i j ν δ Q :=
    ⟨κ, hκ, M, n₀, fun m hm n hn hs hu => hQ m n (hp m hm n hn hs hu)⟩
  obtain ⟨K', hK', κ', hκ', M', n₁, hw⟩ := hC₀ C hC θ hθ δ (part fun _ _ hq => hq.1.1)
    (part fun _ _ hq => hq.1.2) ⟨ρ, hρ, hρ', K, part fun _ _ hq => hq.2⟩
  exact ⟨δ, hδ, κ', hκ', M', n₁, K', hK', hw⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
