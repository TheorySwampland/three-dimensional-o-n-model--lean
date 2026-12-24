module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Finite
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Peak
import Mathlib.Tactic

/-! The positive matrix of one hidden sign,
uniform-phase-diagram/center/sign.md, lines 44–56, inequality (3). For a
symmetric nonnegative coupling and a nonnegative vector `a`, the matrix
`split J a r` has nonnegative entries and is at most the square of
`magnet J a r` as a quadratic form, for every real amplitude `r`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Filter Finset
open scoped Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ}

section Even

theorem average_abs (f : (V → ℝ) → ℝ) (r : V → ℝ) :
    average J f (fun x => |r x|) = average J f r := by
  let σ : V → ℤˣ := fun x => if 0 ≤ r x then 1 else -1
  have h (s : V → ℤˣ) : signed (s * σ) r = signed s fun x => |r x| := by
    funext x
    by_cases hx : 0 ≤ r x
    · simp [signed, σ, hx, abs_of_nonneg hx]
    · simp [signed, σ, hx, abs_of_neg (not_le.mp hx)]
  have h1 := Equiv.sum_comp (Equiv.mulRight σ)
    fun s => f (signed s r) * Real.exp (energy J (signed s r))
  simp only [Equiv.coe_mulRight, h] at h1
  rw [average, average, h1]

omit [Fintype V] in
theorem sweep_abs {f : (V → ℝ) → ℝ} (hf : ∀ r : V → ℝ, f (fun x => |r x|) = f r) (i : V)
    (r : V → ℝ) : sweep i f (fun x => |r x|) = sweep i f r := by
  have h (t : ℝ) : f (update (fun x => |r x|) i t) = f (update r i t) := by
    rw [← hf (update (fun x => |r x|) i t), ← hf (update r i t)]
    congr 1
    funext x
    by_cases hx : x = i
    · subst hx
      simp
    · simp [hx]
  have hn (t : ℝ) : f (update r i (-t)) = f (update r i t) := by
    rw [← hf (update r i (-t)), ← hf (update r i t)]
    congr 1
    funext x
    by_cases hx : x = i
    · subst hx
      simp
    · simp [hx]
  simp only [sweep, h]
  rcases le_total 0 (r i) with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr]
    have h1 : ∫ t in (0:ℝ)..(-r i), f (update r i t) = -∫ t in (0:ℝ)..r i, f (update r i t) := by
      have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := r i)
        fun t => f (update r i t)
      simp only [hn, neg_zero] at h2
      rw [h2, intervalIntegral.integral_symm]
    rw [h1, neg_mul_neg]

theorem four_abs (i k j l : V) (r : V → ℝ) :
    four J i k j l (fun x => |r x|) = four J i k j l r := by
  have h (n : ℕ) : ∀ (i : V) (r : V → ℝ),
      walk J (fun x => if x = k then pair J j l else 0) n i (fun x => |r x|) =
        walk J (fun x => if x = k then pair J j l else 0) n i r := by
    induction n with
    | zero =>
      intro i r
      refine sweep_abs (fun r => ?_) i r
      rw [source_apply, source_apply, pair, average_abs]
    | succ n ih =>
      intro i r
      refine sweep_abs (f := fun r => ∑ x, J i x *
        walk J (fun x => if x = k then pair J j l else 0) n x r) (fun r => ?_) i r
      exact sum_congr rfl fun x _ => by rw [ih]
  exact tsum_congr fun n => h n i r

theorem crossing_abs (a v r : V → ℝ) : crossing J a v (fun x => |r x|) = crossing J a v r := by
  simp only [crossing, four_abs]

end Even

section Limit

variable {ρ : V → ℝ}

/-- The copies of the vertices with two further indices for the form of `a`. -/
private abbrev Copy (V : Type*) (n : ℕ) := (V × Fin n) ⊕ Bool

/-- The inequality with a power of the peak as a weight. -/
private theorem peak_inequality (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    {a : V → ℝ} (ha : ∀ y, 0 ≤ a y) (v : V → ℝ) (hρ : ∀ x, 0 < ρ x) (x₀ : V) {n : ℕ}
    (hn : ∀ y, rate J y < 2 * n / ρ y ^ 2) :
    (∫ r, peak ρ r ^ n * partition J r) * (∫ r, peak ρ r ^ n * crossing J a v r) ≤
      (∫ r, peak ρ r ^ n * average J (fun ξ => linear a ξ * linear v ξ) r) ^ 2 := by
  obtain ⟨k, hk, hkr⟩ := peak_pow hρ n
  let S : Finset (Copy V n) := univ.map Embedding.inl
  let x : Copy V n → V := Sum.elim Prod.fst fun _ => x₀
  let c : Copy V n → V → ℝ := Sum.elim (fun s => Pi.single s.1 1) fun _ => a
  have hsq (r : V → ℝ) : square x S r = ∏ y, (r y ^ 2) ^ n := by
    simp only [square, S, prod_map, Embedding.inl_apply, x, Sum.elim_inl]
    rw [Fintype.prod_prod_type]
    simp
  have hm (f : (V → ℝ) → ℝ) : ∫ r, peak ρ r ^ n * f r =
      k * moment (fun y => 2 * n / ρ y ^ 2) x S f := by
    rw [moment, ← integral_const_mul]
    congr 1
    funext r
    rw [hkr r, hsq]
    ring
  have h := moment_inequality hJ hJ0 hn v (S := S) (i := .inr true) (j := .inr false)
    (by simp [S]) (by simp [S]) (by simp) (c := c) (x := x) (a := a)
    (by
      intro s hs
      obtain ⟨t, -, rfl⟩ := mem_map.mp hs
      rfl) rfl rfl
    (by
      intro s y
      rcases s with s | s
      · simp only [c, Sum.elim_inl, Pi.single_apply]
        split_ifs <;> norm_num
      · exact ha y)
  rw [hm, hm, hm]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg k)
  linarith

omit [DecidableEq V] in
/-- Powers of the peak concentrate even functions at the prescribed amplitudes. -/
theorem tendsto_peak (hρ : ∀ x, 0 < ρ x) {κ : V → ℝ} (hκ : ∀ y, 0 ≤ κ y)
    {f : (V → ℝ) → ℝ} (hf : Tame κ f) (he : ∀ r : V → ℝ, f (fun x => |r x|) = f r) :
    Tendsto (fun n : ℕ => (∫ r, peak ρ r ^ n * f r) / ∫ r, peak ρ r ^ n) atTop (𝓝 (f ρ)) := by
  have hev : ∀ᶠ n : ℕ in atTop, ∀ y, κ y < 2 * n / ρ y ^ 2 := by
    refine eventually_all.mpr fun y => ?_
    have h1 : 0 < ρ y ^ 2 := by have := hρ y; positivity
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (κ y * ρ y ^ 2))]
      with n hn
    rw [lt_div_iff₀ h1]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  have hint {g : (V → ℝ) → ℝ} (hg : Tame κ g) (n : ℕ) (hn : n₀ ≤ n) :
      Integrable fun r => peak ρ r ^ n * g r := by
    obtain ⟨k, -, hkr⟩ := peak_pow hρ n
    have h1 := (integrable_moment hg (hn₀ n hn) (Prod.fst : V × Fin n → V) univ).const_mul k
    refine h1.congr (.of_forall fun r => ?_)
    have hsq : square (Prod.fst : V × Fin n → V) univ r = ∏ y, (r y ^ 2) ^ n := by
      simp only [square]
      rw [Fintype.prod_prod_type]
      simp
    change k * (_ * (_ * g r)) = peak ρ r ^ n * g r
    rw [hkr r, hsq]
    ring
  have h1 : ∀ n, n₀ ≤ n → Integrable fun r => peak ρ r ^ n := fun n hn => by
    simpa using hint (Tame.const hκ 1) n hn
  let g (r : V → ℝ) : ℝ := |f r - f ρ|
  have hgt : Tame κ g := (hf.add (Tame.const hκ (-f ρ))).of_abs_le
    ((hf.1.sub continuous_const).abs) fun r => by simp only [g, abs_abs, sub_eq_add_neg, le_refl]
  have hz : ∀ r : V → ℝ, (∀ x, r x ^ 2 = ρ x ^ 2) → g r = 0 := by
    intro r hr
    have : (fun x => |r x|) = ρ := by
      funext x
      rw [← abs_of_pos (hρ x)]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (hr x)
    simp only [g]
    rw [← he r, this, sub_self, abs_zero]
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hpk := eventually_peak_le (μ := (volume : Measure (V → ℝ))) (continuous_peak ρ)
    (peak_nonneg ρ) (peak_le_one ρ) (peak_self hρ) (g := g) (fun r => abs_nonneg _)
    (fun ε hε => peak_separated hρ hgt.1 hz hε) h1 (fun n hn => hint hgt n hn) (half_pos hε)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hpk
  refine ⟨max n₀ n₁, fun n hn => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn.le
  have hN : 0 < ∫ r, peak ρ r ^ n := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := ρ) ((continuous_peak ρ).pow n) (h1 n hn0)
      (fun r => pow_nonneg (peak_nonneg ρ r) n) ?_
    rw [peak_self hρ, one_pow]
    exact one_ne_zero
  have h2 := hn₁ n ((le_max_right _ _).trans hn.le)
  have h3 : (∫ r, peak ρ r ^ n * f r) / (∫ r, peak ρ r ^ n) - f ρ =
      (∫ r, peak ρ r ^ n * (f r - f ρ)) / ∫ r, peak ρ r ^ n := by
    have : (fun r => peak ρ r ^ n * (f r - f ρ)) = fun r => peak ρ r ^ n * f r - peak ρ r ^ n * f ρ := by
      funext r
      ring
    rw [this, integral_sub (hint hf n hn0) ((h1 n hn0).mul_const _), integral_mul_const]
    field_simp
  rw [Real.dist_eq, h3, abs_div, abs_of_pos hN, div_lt_iff₀ hN]
  have h4 : |∫ r, peak ρ r ^ n * (f r - f ρ)| ≤ ∫ r, peak ρ r ^ n * g r := by
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    congr 1
    funext r
    rw [abs_mul, abs_of_nonneg (pow_nonneg (peak_nonneg ρ r) n)]
  have h5 : ε / 2 * ∫ r, peak ρ r ^ n < ε * ∫ r, peak ρ r ^ n :=
    mul_lt_mul_of_pos_right (half_lt_self hε) hN
  linarith

end Limit

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {a : V → ℝ} (ha : ∀ y, 0 ≤ a y)
include hJ hJ0

theorem tame_crossing (a v : V → ℝ) : Tame (rate J) (crossing J a v) :=
  Tame.sum (rate_nonneg hJ0) _ fun i _ => Tame.sum (rate_nonneg hJ0) _ fun j _ =>
    Tame.sum (rate_nonneg hJ0) _ fun k _ => Tame.sum (rate_nonneg hJ0) _ fun l _ =>
      (tame_four hJ hJ0 i k j l).const_mul _

include ha

/-- The inequality without the common normalization. -/
theorem partition_mul_crossing_le (v r : V → ℝ) : partition J r * crossing J a v r ≤
    average J (fun ξ => linear a ξ * linear v ξ) r ^ 2 := by
  have hκ := rate_nonneg hJ0
  have hZ : Tame (rate J) (partition J) := tame_average hJ hJ0 (Tame.const (fun _ => le_rfl) 1)
  have hU : Tame (rate J) (average J fun ξ => linear a ξ * linear v ξ) := by
    refine tame_average hJ hJ0 (tame_linear_mul (fun _ => le_rfl) ?_ a)
    simpa using tame_linear_mul (fun _ => le_rfl) (Tame.const (fun _ => le_rfl) 1) v
  have hW := tame_crossing hJ hJ0 a v
  have hpos : ∀ ρ : V → ℝ, (∀ x, 0 < ρ x) → partition J ρ * crossing J a v ρ ≤
      average J (fun ξ => linear a ξ * linear v ξ) ρ ^ 2 := by
    intro ρ hρ
    rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
    · have : crossing J a v ρ = 0 := by simp [crossing]
      rw [this, mul_zero]
      positivity
    refine le_of_tendsto_of_tendsto
      ((tendsto_peak hρ hκ hZ fun r => average_abs _ r).mul
        (tendsto_peak hρ hκ hW fun r => crossing_abs a v r))
      ((tendsto_peak hρ hκ hU fun r => average_abs _ r).pow 2) ?_
    have hev : ∀ᶠ n : ℕ in atTop, ∀ y, rate J y < 2 * n / ρ y ^ 2 := by
      refine eventually_all.mpr fun y => ?_
      have h1 : 0 < ρ y ^ 2 := by have := hρ y; positivity
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (rate J y * ρ y ^ 2))] with n hn
      rw [lt_div_iff₀ h1]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    filter_upwards [hev] with n hn
    have h := peak_inequality hJ hJ0 ha v hρ x₀ hn
    rw [div_mul_div_comm, div_pow, ← sq]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  have hlim : Tendsto (fun n : ℕ => fun x => |r x| + 1 / ((n:ℝ) + 1)) atTop
      (𝓝 fun x => |r x|) := by
    refine tendsto_pi_nhds.mpr fun x => ?_
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := le_of_tendsto_of_tendsto'
    (((hZ.1.mul hW.1).tendsto _).comp hlim) (((hU.1.pow 2).tendsto _).comp hlim)
    fun n => hpos _ fun x => by positivity
  change partition J (fun x => |r x|) * crossing J a v (fun x => |r x|) ≤
    average J _ (fun x => |r x|) ^ 2 at h
  rwa [partition, average_abs, average_abs, crossing_abs] at h

/-- The second inequality of sign.md (3) as a quadratic form in a signed vector. -/
theorem split_form_le (r v : V → ℝ) : ∑ i, ∑ j, v i * v j * split J a r i j ≤
    (∑ i, v i * magnet J a r i) ^ 2 := by
  have hZ := partition_pos (J := J) r
  have h1 : ∑ i, ∑ j, v i * v j * split J a r i j = crossing J a v r / partition J r := by
    rw [crossing_eq, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc, split, sum_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun l _ => by rw [cross, mul_div_assoc]
  have h2 : ∑ i, v i * magnet J a r i =
      average J (fun ξ => linear a ξ * linear v ξ) r / partition J r := by
    rw [average_quadratic, sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [magnet, mul_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [kernel, pair_comm]
    ring
  rw [h1, h2, div_pow, div_le_div_iff₀ hZ (by positivity)]
  have := mul_le_mul_of_nonneg_left (partition_mul_crossing_le hJ hJ0 ha v r) hZ.le
  linarith

/-- The matrix `magnet i * magnet j - split i j` is positive semidefinite. -/
theorem split_form_nonneg (r v : V → ℝ) : 0 ≤ ∑ i, ∑ j,
    v i * v j * (magnet J a r i * magnet J a r j - split J a r i j) := by
  have h := split_form_le hJ hJ0 ha r v
  have e : (∑ i, v i * magnet J a r i) ^ 2 =
      ∑ i, ∑ j, v i * v j * (magnet J a r i * magnet J a r j) := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [mul_sub, sum_sub_distrib]
  rw [← e]
  exact sub_nonneg.mpr h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
