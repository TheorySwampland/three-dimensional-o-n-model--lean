module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Shell

/-! The time of the first arm at one inner radius, reconnect/backward.md (9), (10). The
bounds of one outer window are collected in `Bounds`. The total time over the inner shell
is bounded for two arms, and for one more arm on every set where the time with fewer arms
is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open MeasureTheory Finset
open Duration (Window windowed unit arm visit stay row spread two windowed_nonneg unit_nonneg
  integrable_spread window window_unit)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Threshold (BoundaryState)
open scoped ComplexConjugate

variable {N : ℕ+} {i j l : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : Window} {a : ℕ}

theorem spread_guard (x y : Site) (σ : SpinConfiguration N) :
    spread i j (guard (unit 0) (unit x) a 2) (guarded (unit y) W (a + 2)) σ =
      spread i j (Multiset.replicate (a + 2) (unit 0)) (Multiset.replicate (a + 2) W) σ *
        (coord i j (σ x) ^ 2 * conj (coord i j (σ y) ^ 2)) := by
  simp only [spread, guard, guarded, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, window_unit, map_pow]
  ring

/-- The square of the total time of the first arm over a set of sites. -/
theorem time_sq (h : BoundaryState β ν) (hij : i ≠ j) (hi : l ≠ i) (hj : l ≠ j) (hW : 0 ≤ W)
    (hA : 0 < arm i j ν W (a + 2)) (S : Finset Site) :
    (∑ x ∈ S, stay i j l ν W (a + 2) x) ^ 2 ≤ 2 / arm i j ν W (a + 2) *
      ∑ y ∈ S, ∑ x ∈ S, windowed i j ν (guard (unit 0) (unit x) a 2)
        (guarded (unit y) W (a + 2)) := by
  let q : Window := ∑ x ∈ S, Finsupp.single x 1
  have hq : 0 ≤ q := sum_nonneg fun x _ => unit_nonneg x
  have hs {M : Type} [AddCommMonoid M] (f : Site → ℝ → M) (h0 : ∀ x, f x 0 = 0)
      (h1 : ∀ x s t, f x (s + t) = f x s + f x t) : q.sum f = ∑ x ∈ S, f x 1 := by
    rw [← Finsupp.sum_finsetSum_index h0 h1]
    exact sum_congr rfl fun x _ => Finsupp.sum_single_index (h0 x)
  have hb := Duration.Cut.cut_bound h hij hi hj W q (a + 2) 1 hW hq (by omega) hA
  rw [hs (fun x t => t * stay i j l ν W (a + 2) x) (fun x => zero_mul _)
    fun x s t => add_mul s t _] at hb
  simp only [one_mul, mul_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  refine hb.trans_eq (congrArg _ ?_)
  have he (σ : SpinConfiguration N) :
      spread i j (Multiset.replicate (a + 2) (unit 0)) (Multiset.replicate (a + 2) W) σ *
        ((‖q.sum fun x t => (t : ℂ) * coord i j (σ x) ^ 2‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ S, ∑ x ∈ S, spread i j (guard (unit 0) (unit x) a 2) (guarded (unit y) W (a + 2)) σ := by
    rw [hs (fun x t => (t : ℂ) * coord i j (σ x) ^ 2) (fun x => by simp)
      fun x s t => by push_cast; ring]
    simp only [Complex.ofReal_one, one_mul]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => (spread_guard x y σ).symm
  simp only [he]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun x _ => integrable_spread _ _,
    Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun x _ => integrable_spread _ _, Complex.re_sum]
  rfl

/-- The bounds of one outer window `W` at one inner radius, on the set `S` of inner sites. The
charge ratio is `c`, the ordinary axial value `g` and the volume `v`. -/
structure Bounds (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window)
    (c g v e K H : ℝ) (E : Site → Site → ℝ) (S : Finset Site) : Prop where
  nonneg : 0 ≤ W
  ne : W ≠ 0
  c_pos : 0 < c
  g_pos : 0 < g
  v_pos : 0 < v
  e_pos : 0 < e
  K_nonneg : 0 ≤ K
  H_nonneg : 0 ≤ H
  arm_pos : ∀ k ∈ Icc 2 4, 0 < arm i j ν W k
  second : c / 2 ≤ arm i j ν W 2
  good : ∀ y ∈ S, ∀ k ∈ Icc 2 4, c / 2 * arm i j ν W k ≤ twice i j ν W k y
  once_le : ∀ y ∈ S, once i j ν W 4 y ≤ 2 * arm i j ν W 4
  lower : ∀ y ∈ S, e * (2 * c ^ 2 * g ^ 2) ≤ charge i j 2 ν y
  weight : ∀ x y, 0 ≤ E x y
  six : ∀ x ∈ S, ∀ y ∈ S, windowed i j ν (guard (unit 0) (unit x) 0 2) (guarded (unit y) W 2) ≤
    K * c ^ 3 * g ^ 2 * E x y
  sum : ∀ y ∈ S, ∑ x ∈ S, E x y ≤ H * v
  card : (S.card : ℝ) ≤ H * v

variable {c g v e K H : ℝ} {E : Site → Site → ℝ} {S S' : Finset Site}

theorem Bounds.mono (hB : Bounds i j ν W c g v e K H E S) (hS : S' ⊆ S) :
    Bounds i j ν W c g v e K H E S' :=
  { hB with
    good := fun y hy => hB.good y (hS hy)
    once_le := fun y hy => hB.once_le y (hS hy)
    lower := fun y hy => hB.lower y (hS hy)
    six := fun x hx y hy => hB.six x (hS hx) y (hS hy)
    sum := fun y hy => (sum_le_sum_of_subset_of_nonneg hS fun x _ _ => hB.weight x y).trans
      (hB.sum y (hS hy))
    card := (Nat.cast_le.mpr (card_le_card hS)).trans hB.card }

section Time

variable (h : BoundaryState β ν) (hij : i ≠ j) (hi : l ≠ i) (hj : l ≠ j)
  (hB : Bounds i j ν W c g v e K H E S)
include h hij hi hj hB

theorem Bounds.stay_nonneg {k : ℕ} (hk : k ∈ Icc 2 4) {y : Site} (hy : y ∈ S) :
    0 ≤ stay i j l ν W k y :=
  Backward.stay_nonneg h hij hi hj hB.nonneg (mem_Icc.mp hk).1
    ((mul_pos (half_pos hB.c_pos) (hB.arm_pos k hk)).trans_le (hB.good y hy k hk))

/-- The total time of two arms. -/
theorem Bounds.time_two : ∑ y ∈ S, stay i j l ν W 2 y ≤ 2 * √K * H * (c * g * v) := by
  have hA := hB.arm_pos 2 (by simp)
  have hc := hB.c_pos
  have hg := hB.g_pos
  have hv := hB.v_pos
  have hH := hB.H_nonneg
  have hK := hB.K_nonneg
  have h1 := time_sq (a := 0) h hij hi hj hB.nonneg hA S
  have h2 : ∑ y ∈ S, ∑ x ∈ S, windowed i j ν (guard (unit 0) (unit x) 0 2)
      (guarded (unit y) W (0 + 2)) ≤ K * c ^ 3 * g ^ 2 * (H * v) * (H * v) := by
    calc _ ≤ ∑ y ∈ S, K * c ^ 3 * g ^ 2 * (H * v) := sum_le_sum fun y hy =>
          (sum_le_sum fun x hx => hB.six x hx y hy).trans (by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (hB.sum y hy) (by positivity))
      _ = S.card * (K * c ^ 3 * g ^ 2 * (H * v)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ H * v * (K * c ^ 3 * g ^ 2 * (H * v)) :=
        mul_le_mul_of_nonneg_right hB.card (by positivity)
      _ = _ := by ring
  have h3 : 2 / arm i j ν W (0 + 2) ≤ 4 / c := by
    rw [div_le_div_iff₀ hA hc]
    have := hB.second
    change 2 * c ≤ 4 * arm i j ν W 2
    linarith
  refine abs_le_of_sq_le_sq' (h1.trans ((mul_le_mul h3 h2 (sum_nonneg fun y _ => sum_nonneg fun x _ =>
    windowed_nonneg h hij ?_ ?_) (by positivity)).trans_eq ?_)) (by positivity) |>.2
  · intro u hu
    rcases Multiset.mem_add.mp hu with h | h <;> rw [Multiset.eq_of_mem_replicate h] <;>
      exact unit_nonneg _
  · intro u hu
    rcases Multiset.mem_add.mp hu with h | h <;> rw [Multiset.eq_of_mem_replicate h]
    exacts [unit_nonneg _, hB.nonneg]
  · rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK]
    field_simp
    ring

/-- The table of (10), in units which do not depend on the scale. -/
theorem Bounds.table_le (ha : a ∈ Icc 1 2) {x y : Site} (hx : x ∈ S) (hy : y ∈ S) :
    windowed i j ν (guard (unit 0) (unit x) a 2) (guarded (unit y) W (a + 2)) ≤
      96 * toll a * K / e * arm i j ν W (a + 2) *
        (stay i j l ν W (a + 2) y * stay i j l ν W (a + 1) y) * E x y := by
  obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
  have k1 : a + 1 ∈ Icc 2 4 := mem_Icc.mpr (by omega)
  have k2 : a + 2 ∈ Icc 2 4 := mem_Icc.mpr (by omega)
  have hc := hB.c_pos
  have hg := hB.g_pos
  have he := hB.e_pos
  have hK := hB.K_nonneg
  have ht := toll_pos a
  have hA := hB.arm_pos _ k2
  have hA' := hB.arm_pos _ k1
  have s1 := hB.stay_nonneg h hij hi hj k1 hy
  have s2 := hB.stay_nonneg h hij hi hj k2 hy
  have g1 := hB.good y hy _ k1
  have q1 := (mul_pos (half_pos hc) hA').trans_le g1
  have q2 := (mul_pos (half_pos hc) hA).trans_le (hB.good y hy _ k2)
  have hr := row_two_le h hij hi hj hB.nonneg (mem_Icc.mp k1).1 hA' hA q1 q2
  set Q := row i j ν W (unit y) (a + 2) 2
  have hQ : 0 ≤ Q := windowed_nonneg h hij
    (fun u hu => Multiset.eq_of_mem_replicate hu ▸ unit_nonneg 0) fun u hu => by
      rcases Multiset.mem_add.mp hu with h | h <;> rw [Multiset.eq_of_mem_replicate h]
      exacts [unit_nonneg _, hB.nonneg]
  have hQ1 : Q * c ≤ 192 * arm i j ν W (a + 2) *
      (stay i j l ν W (a + 2) y * stay i j l ν W (a + 1) y) := by
    have hf : ((a + 1 - 1).factorial : ℝ) = 1 ∧ a = 1 ∨ ((a + 1 - 1).factorial : ℝ) = 2 ∧ a = 2 := by
      rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl <;> simp
    have h1 : Q / (a + 1 - 1).factorial * (c / 2 * arm i j ν W (a + 1)) ≤
        48 * (arm i j ν W (a + 2) * stay i j l ν W (a + 2) y) *
          (arm i j ν W (a + 1) * stay i j l ν W (a + 1) y) := by
      refine (mul_le_mul_of_nonneg_left g1 (by positivity)).trans (hr.trans ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (by positivity)
      rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    have h2 : Q / (a + 1 - 1).factorial * (c / 2) ≤
        48 * (arm i j ν W (a + 2) * stay i j l ν W (a + 2) y) * stay i j l ν W (a + 1) y := by
      refine le_of_mul_le_mul_right ?_ hA'
      linarith only [h1]
    have h3 : 0 ≤ arm i j ν W (a + 2) * stay i j l ν W (a + 2) y * stay i j l ν W (a + 1) y := by
      positivity
    rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] at h2 <;> linarith only [h2, h3]
  have hb := double_background h hij hB.nonneg hB.ne x y a
  have e1 : windowed i j ν (guard (unit 0) (unit x) a 0) (guarded (unit y) W a) = Q := by
    simp [Q, row, guard, guarded]
  have e2 : windowed i j ν (guard (unit 0) (unit x) 0 0) (guarded (unit y) W 0) =
      charge i j 2 ν y := by
    rw [← Combine.windowed_replicate h.stationary]
    simp [guard, guarded]
  rw [e1, e2] at hb
  set T := windowed i j ν (guard (unit 0) (unit x) a 2) (guarded (unit y) W (a + 2))
  have hT : 0 ≤ T := windowed_nonneg h hij (fun u hu => by
      rcases Multiset.mem_add.mp hu with h | h <;> rw [Multiset.eq_of_mem_replicate h] <;>
        exact unit_nonneg _) fun u hu => by
      rcases Multiset.mem_add.mp hu with h | h <;> rw [Multiset.eq_of_mem_replicate h]
      exacts [unit_nonneg _, hB.nonneg]
  have h1 := (mul_le_mul_of_nonneg_left (hB.lower y hy) hT).trans (hb.trans
    (mul_le_mul_of_nonneg_left (hB.six x hx y hy) (mul_nonneg ht.le hQ)))
  have hw := hB.weight x y
  have h2 := mul_le_mul_of_nonneg_left hQ1 (by positivity : 0 ≤ toll a * K * c ^ 2 * g ^ 2 * E x y)
  have h3 : T * (e * (2 * c ^ 2 * g ^ 2)) ≤ 96 * toll a * K / e * arm i j ν W (a + 2) *
      (stay i j l ν W (a + 2) y * stay i j l ν W (a + 1) y) * E x y * (e * (2 * c ^ 2 * g ^ 2)) := by
    refine h1.trans (Eq.trans_le ?_ (h2.trans_eq ?_))
    · ring
    · field_simp
      ring
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- The total time of one more arm on a set where the time of the fewer arms is bounded. -/
theorem Bounds.time_next (ha : a ∈ Icc 1 2) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y ∈ S, stay i j l ν W (a + 1) y ≤ L) :
    ∑ y ∈ S, stay i j l ν W (a + 2) y ≤ 192 * toll a * K / e * H * v * L := by
  obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
  have k1 : a + 1 ∈ Icc 2 4 := mem_Icc.mpr (by omega)
  have k2 : a + 2 ∈ Icc 2 4 := mem_Icc.mpr (by omega)
  have hA := hB.arm_pos _ k2
  have he := hB.e_pos
  have hK := hB.K_nonneg
  have hH := hB.H_nonneg
  have hv := hB.v_pos
  have ht := toll_pos a
  set s := ∑ y ∈ S, stay i j l ν W (a + 2) y
  have hs : 0 ≤ s := sum_nonneg fun y hy => hB.stay_nonneg h hij hi hj k2 hy
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  let A := 96 * toll a * K / e * arm i j ν W (a + 2)
  have hA0 : 0 ≤ A := by positivity
  have h2 : ∑ y ∈ S, ∑ x ∈ S, windowed i j ν (guard (unit 0) (unit x) a 2)
      (guarded (unit y) W (a + 2)) ≤ A * (H * v) * L * s := by
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    have s1 := hB.stay_nonneg h hij hi hj k1 hy
    have s2 := hB.stay_nonneg h hij hi hj k2 hy
    calc _ ≤ ∑ x ∈ S, A * (stay i j l ν W (a + 2) y * stay i j l ν W (a + 1) y) * E x y :=
          sum_le_sum fun x hx => hB.table_le h hij hi hj ha hx hy
      _ = A * (stay i j l ν W (a + 2) y * stay i j l ν W (a + 1) y) * ∑ x ∈ S, E x y := by
          rw [mul_sum]
      _ ≤ A * (stay i j l ν W (a + 2) y * L) * (H * v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL y hy) s2) hA0)
            (hB.sum y hy) (sum_nonneg fun x _ => hB.weight x y) (by positivity)
      _ = _ := by ring
  have h3 := (time_sq h hij hi hj hB.nonneg hA S).trans
    (mul_le_mul_of_nonneg_left h2 (div_nonneg two_pos.le hA.le))
  refine le_of_mul_le_mul_right ?_ h0
  calc s * s = s ^ 2 := (sq s).symm
    _ ≤ _ := h3
    _ = _ := by
      simp only [A]
      field_simp
      ring

end Time

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
