module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Concentrate
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Growth

/-! A bounded uniformly continuous function of the squared amplitudes may be replaced by
its value at the fractions of the occupied slots, with a relative error which vanishes
uniformly in the set of slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory
open FixedCenter.Large.Wick Stiffness.Predict
open scoped Topology

variable {V : Type} [Fintype V] {N : ℕ+} {κ : V → ℝ} {f : (V → ℝ) → ℝ}

/-- A modulus of continuity by a quadratic function. -/
theorem exists_quadratic {F : (V → ℝ) → ℝ} (hF : UniformContinuous F) {B : ℝ}
    (hB : ∀ q, |F q| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ q s : V → ℝ, |F q - F s| ≤ ε + A * ∑ x, (s x - q x) ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hF ε hε
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨2 * B / δ ^ 2, by positivity, fun q s => ?_⟩
  have h0 : 0 ≤ ∑ x, (s x - q x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  by_cases hd : dist q s < δ
  · have h1 := h hd
    rw [Real.dist_eq] at h1
    have : 0 ≤ 2 * B / δ ^ 2 * ∑ x, (s x - q x) ^ 2 := by positivity
    linarith
  · have h1 : ∃ x, δ ≤ dist (q x) (s x) := by
      by_contra hx
      push Not at hx
      exact hd ((dist_pi_lt_iff hδ).mpr hx)
    obtain ⟨x, hx⟩ := h1
    have h2 : δ ^ 2 ≤ ∑ x, (s x - q x) ^ 2 := by
      calc δ ^ 2 ≤ dist (q x) (s x) ^ 2 := pow_le_pow_left₀ hδ.le hx 2
        _ = (s x - q x) ^ 2 := by rw [Real.dist_eq, sq_abs]; ring
        _ ≤ _ := Finset.single_le_sum (f := fun x => (s x - q x) ^ 2)
          (fun x _ => sq_nonneg _) (Finset.mem_univ x)
    have h3 : |F q - F s| ≤ 2 * B := by
      have := abs_sub (F q) (F s)
      linarith [hB q, hB s]
    have h4 : 2 * B ≤ 2 * B / δ ^ 2 * ∑ x, (s x - q x) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

theorem tame_bell (κ : V → ℝ) : Tame κ (bell κ) :=
  ⟨continuous_bell κ, fun ε hε => ⟨1, zero_le_one, fun r => by
    rw [abs_of_pos (bell_pos κ r), one_mul]
    exact bell_mono (fun x => by linarith) r⟩⟩

theorem tame_major (N : ℕ+) (l : ℝ) : Tame (fun _ : V => l) (major N l) := by
  have h := tame_slack (N := N) (tame_bell fun _ : V => l) fun _ => 0
  refine h.of_abs_le (continuous_radius.mul (continuous_bell _)) fun r => ?_
  simp [slack, major]

theorem major_nonneg (l : ℝ) (r : V → ℝ) : 0 ≤ major N l r :=
  mul_nonneg (radius_nonneg r) (bell_pos _ r).le

theorem tame_offset (hf : Tame κ f) (x : V) (q : ℝ) : Tame κ fun r => (r x ^ 2 - q) ^ 2 * f r := by
  have h {g : (V → ℝ) → ℝ} (hg : Tame κ g) : Tame κ fun r => (r x ^ 2 - q) * g r := by
    refine (((hg.coord_mul x).coord_mul x).add (hg.const_mul (-q))).of_abs_le
      ((((continuous_apply x).pow 2).sub continuous_const).mul hg.1) fun r => le_of_eq ?_
    congr 1
    ring
  refine (h (h hf)).of_abs_le ((((((continuous_apply x).pow 2).sub continuous_const)).pow 2).mul
    hf.1) fun r => le_of_eq ?_
  congr 1
  ring

theorem moment_mono {ι : Type} {d : V → ℝ} (hd : ∀ y, κ y < d y) {F G : (V → ℝ) → ℝ}
    (hF : Tame κ F) (hG : Tame κ G) (h : ∀ r, F r ≤ G r) (π : ι → V) (T : Finset ι) :
    moment d π T F ≤ moment d π T G :=
  integral_mono (integrable_moment hF hd π T) (integrable_moment hG hd π T) fun r =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h r)
      (Finset.prod_nonneg fun _ _ => sq_nonneg _)) (bell_pos _ r).le

theorem moment_nonneg {ι : Type} {d : V → ℝ} {F : (V → ℝ) → ℝ} (h : ∀ r, 0 ≤ F r) (π : ι → V)
    (T : Finset ι) : 0 ≤ moment d π T F :=
  integral_nonneg fun r => mul_nonneg (bell_pos _ r).le (mul_nonneg
    (Finset.prod_nonneg fun _ _ => sq_nonneg _) (h r))

variable [DecidableEq V]

/-- The replacement, with one threshold for all sets of slots. -/
theorem eventually_replace {l : ℝ} (hl : 0 ≤ l) {F : (V → ℝ) → ℝ} (hF : UniformContinuous F)
    {B : ℝ} (hB : ∀ q, |F q| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {τ : Type} (π : τ → V) (T : Finset τ), (∀ y, count π T y ≤ n) →
      moment (fun _ => 2 * n) π T (fun r => |F (fun y => (count π T y : ℝ) / n) -
          F fun y => r y ^ 2| * major N l r) ≤
        ε * moment (fun _ => 2 * n) π T (major N l) := by
  obtain ⟨A, hA, hA'⟩ := exists_quadratic hF hB (half_pos hε)
  have ht : Tendsto (fun n : ℕ => A * (Fintype.card V * (width N l / n))) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (width N l)).const_mul
      (Fintype.card V : ℝ)).const_mul A
    simpa using this
  filter_upwards [ht.eventually_le_const (half_pos hε), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop l] with n hn hn1 hnl τ π T hT
  have hd : ∀ _ : V, l < 2 * (n:ℝ) := fun _ => by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hm := tame_major (V := V) N l
  have hq (x : V) := tame_offset hm x ((count π T x : ℝ) / n)
  have hsum : Tame (fun _ : V => l) fun r => ∑ x, A * ((r x ^ 2 - (count π T x : ℝ) / n) ^ 2 *
      major N l r) := Tame.sum (fun _ => hl) _ fun x _ => (hq x).const_mul A
  have hG : Tame (fun _ : V => l) fun r => ε / 2 * major N l r +
      ∑ x, A * ((r x ^ 2 - (count π T x : ℝ) / n) ^ 2 * major N l r) := (hm.const_mul _).add hsum
  have hle (r : V → ℝ) : |F (fun y => (count π T y : ℝ) / n) - F fun y => r y ^ 2| *
      major N l r ≤ ε / 2 * major N l r +
        ∑ x, A * ((r x ^ 2 - (count π T x : ℝ) / n) ^ 2 * major N l r) := by
    refine (mul_le_mul_of_nonneg_right (hA' _ _) (major_nonneg l r)).trans_eq ?_
    rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  have hcF : Continuous F := hF.continuous
  refine (moment_mono (G := fun r => ε / 2 * major N l r + ∑ x, A *
    ((r x ^ 2 - (count π T x : ℝ) / n) ^ 2 * major N l r)) hd (hG.of_abs_le ?_ fun r => ?_) hG hle
      π T).trans ?_
  · exact (continuous_const.sub (hcF.comp (continuous_pi fun y =>
      (continuous_apply y).pow 2))).abs.mul hm.1
  · rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (major_nonneg l r))]
    exact (hle r).trans (le_abs_self _)
  · rw [moment_add (hm.const_mul _) hsum hd, moment_const_mul,
      moment_sum (fun _ => hl) _ (fun x _ => (hq x).const_mul A) hd]
    have h1 (x : V) (_ : x ∈ Finset.univ) : moment (fun _ => 2 * (n:ℝ)) π T (fun r =>
        A * ((r x ^ 2 - (count π T x : ℝ) / n) ^ 2 * major N l r)) ≤
          A * (width N l / n * moment (fun _ => 2 * (n:ℝ)) π T (major N l)) := by
      rw [moment_const_mul]
      exact mul_le_mul_of_nonneg_left (moment_square_le π hl hn1 hnl.le hT x) hA
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h2
    have h3 := mul_le_mul_of_nonneg_right hn (moment_nonneg (d := fun _ => 2 * (n:ℝ))
      (major_nonneg (V := V) (N := N) l) π T)
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
