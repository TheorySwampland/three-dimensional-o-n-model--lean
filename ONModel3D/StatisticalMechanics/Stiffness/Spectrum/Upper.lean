module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Curvature

/-! Small curvature at one transverse frequency on large prisms bounds the
normal symbol of a coordinate rotation near zero momentum. The bound compares
positive kernels, so it holds at every nonzero momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open Filter MeasureTheory Twist Ward PhaseDiagram
open FixedCenter.Large (stiffness side)
open FixedCenter.Large.Spectrum (energy energy_map move_apply variation time_bound)
open scoped Topology

variable {N : ℕ+} {β ε : ℝ} {p q : Fin N}

/-- The point mass at the origin. -/
def delta (x : Site) : ℝ := if x = 0 then 1 else 0

/-- The kernel of the square of a difference. -/
def square (y x : Site) : ℝ := 2 * delta x - delta (x + y) - delta (x + -y)

theorem energy_extend (s : Finset Site) (c : Site → ℝ) :
    energy (extend s c) = ∑ x ∈ s, c x ^ 2 := by
  rw [energy, sum_extend (g := fun _ x => x ^ 2) _ _ fun _ => zero_pow two_ne_zero]

theorem sum_delta (s : Finset Site) (c : Site → ℝ) (y : Site) :
    ∑ x ∈ s, ∑ z ∈ s, c x * c z * delta (x - z + y) =
      ∑ x ∈ s, extend s c (x + y) * extend s c x := by
  refine Finset.sum_congr rfl fun x hx => ?_
  have h (z : Site) : delta (x - z + y) = if x + y = z then 1 else 0 :=
    if_congr (by rw [sub_add_eq_add_sub, sub_eq_zero]) rfl rfl
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, extend_apply, ite_eq_left hx]
  split_ifs <;> ring

theorem sum_square (s : Finset Site) (c : Site → ℝ) (y : Site) :
    ∑ x ∈ s, ∑ z ∈ s, c x * c z * square y (x - z) =
      energy (shift y (extend s c) - extend s c) := by
  have he : energy (shift y (extend s c)) = energy (extend s c) :=
    energy_map sub_left_injective _
  have h0 := sum_delta s c 0
  have h1 := sum_delta s c y
  have h2 : ∑ x ∈ s, ∑ z ∈ s, c x * c z * delta (x - z + -y) =
      ∑ x ∈ s, extend s c (x + y) * extend s c x := by
    rw [← h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [mul_comm (c z)]
    congr 1
    refine if_congr ?_ rfl rfl
    rw [← neg_eq_zero]
    refine Eq.congr_left ?_
    abel
  have h3 : ∑ x ∈ s, extend s c (x + 0) * extend s c x = energy (extend s c) := by
    rw [energy_extend]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [add_zero, extend_apply, ite_eq_left hx, sq]
  rw [energy_difference _ _ (support_extend s c), he]
  simp only [move_apply]
  rw [← h1]
  simp only [square, mul_sub, Finset.sum_sub_distrib, h2, ← h1]
  rw [← h3, ← h0]
  simp only [add_zero, Finset.mul_sum]
  have h4 (x z : Site) : c x * c z * (2 * delta (x - z)) = 2 * (c x * c z * delta (x - z)) := by ring
  simp only [h4, ← Finset.mul_sum]
  ring

/-- The kernel which dominates the normal twist. -/
def major (β ε : ℝ) (d : ℕ) (x : Site) : ℝ := ε * delta x + β / d * ∑ h ∈ Finset.range d,
  (square (Pi.single 1 ((h + 1 : ℕ) : ℤ)) x + square (Pi.single 2 ((h + 1 : ℕ) : ℤ)) x)

theorem sum_major (s : Finset Site) (c : Site → ℝ) (d : ℕ) :
    ∑ x ∈ s, ∑ y ∈ s, c x * c y * major β ε d (x - y) =
      ε * energy (extend s c) + β * (variation 1 2 d (extend s c) / d) := by
  have h0 : ∑ x ∈ s, ∑ y ∈ s, c x * c y * delta (x - y) = energy (extend s c) := by
    have h := sum_delta s c 0
    simp only [add_zero] at h
    rw [h, energy_extend]
    exact Finset.sum_congr rfl fun x hx => by rw [extend_apply, ite_eq_left hx, sq]
  have h1 : ∑ x ∈ s, ∑ y ∈ s, c x * c y * ∑ h ∈ Finset.range d,
      (square (Pi.single 1 ((h + 1 : ℕ) : ℤ)) (x - y) +
        square (Pi.single 2 ((h + 1 : ℕ) : ℤ)) (x - y)) = variation 1 2 d (extend s c) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [mul_add, Finset.sum_add_distrib]
    rw [sum_square, sum_square]
  have h2 (x y : Site) : c x * c y * major β ε d (x - y) = ε * (c x * c y * delta (x - y)) +
      β / d * (c x * c y * ∑ h ∈ Finset.range d, (square (Pi.single 1 ((h + 1 : ℕ) : ℤ)) (x - y) +
        square (Pi.single 2 ((h + 1 : ℕ) : ℤ)) (x - y))) := by
    unfold major
    ring
  simp only [h2, Finset.sum_add_distrib (s := s), ← Finset.mul_sum (s := s)]
  rw [h0, h1]
  ring

/-- The symbol of the dominating kernel. -/
def majorSymbol (β ε : ℝ) (d : ℕ) (k : Momentum) : ℂ := (ε : ℂ) * 1 + ((β / d : ℝ) : ℂ) *
  ∑ h ∈ Finset.range d, ((((2 : ℝ) : ℂ) * 1 - wave (Pi.single 1 ((h + 1 : ℕ) : ℤ)) k * 1 -
    wave (-Pi.single 1 ((h + 1 : ℕ) : ℤ)) k * 1) + (((2 : ℝ) : ℂ) * 1 -
      wave (Pi.single 2 ((h + 1 : ℕ) : ℤ)) k * 1 - wave (-Pi.single 2 ((h + 1 : ℕ) : ℤ)) k * 1))

theorem reads_square (y : Site) : Reads (square y)
    fun k => ((2 : ℝ) : ℂ) * 1 - wave y k * 1 - wave (-y) k * 1 :=
  ((reads_delta.smul 2).sub (reads_delta.shift y)).sub (reads_delta.shift (-y))

theorem reads_major (β ε : ℝ) (d : ℕ) : Reads (major β ε d) (majorSymbol β ε d) :=
  (reads_delta.smul ε).add ((Reads.sum (Finset.range d) fun h : ℕ =>
    (reads_square (Pi.single 1 ((h + 1 : ℕ) : ℤ))).add
      (reads_square (Pi.single 2 ((h + 1 : ℕ) : ℤ)))).smul (β / d))

theorem continuous_majorSymbol (β ε : ℝ) (d : ℕ) : Continuous (majorSymbol β ε d) := by
  have h (x : Site) := continuous_wave x
  unfold majorSymbol
  fun_prop

theorem square_symbol_le (i : Fin 3) (n : ℤ) (k : Momentum) :
    (((2 : ℝ) : ℂ) * 1 - wave (Pi.single i n) k * 1 - wave (-Pi.single i n) k * 1).re ≤
      ((n : ℝ) * k i) ^ 2 := by
  rw [← Pi.single_neg, wave_single, wave_single]
  simp only [mul_one, Complex.sub_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re,
    Int.cast_neg, neg_mul, Real.cos_neg]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := (n : ℝ) * k i)]

/-- Near zero momentum the dominating symbol is close to its value at zero. -/
theorem majorSymbol_le (hβ : 0 ≤ β) {d : ℕ} (hd : 0 < d) (k : Momentum) :
    (majorSymbol β ε d k).re ≤ ε + β * d ^ 2 * momentumSq k := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hm : k 1 ^ 2 + k 2 ^ 2 ≤ momentumSq k := by
    rw [momentumSq, Fin.sum_univ_three]
    linarith only [sq_nonneg (k 0)]
  rw [majorSymbol, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.one_re,
    mul_one, Complex.re_sum]
  refine add_le_add le_rfl ?_
  have h (n : ℕ) (hn : n ∈ Finset.range d) := by
    have h1 := square_symbol_le 1 ((n + 1 : ℕ) : ℤ) k
    have h2 := square_symbol_le 2 ((n + 1 : ℕ) : ℤ) k
    have h3 : (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [Int.cast_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Finset.mem_range.mp hn) 2
    have h4 := mul_le_mul h3 hm (by positivity) (sq_nonneg (d:ℝ))
    rw [mul_pow] at h1 h2
    exact (Complex.add_re _ _).trans_le ((add_le_add h1 h2).trans
      ((mul_add _ _ _).symm.trans_le h4))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Small curvature on arbitrarily large prisms bounds the normal symbol. -/
theorem symbol_upper (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hpq : p ≠ q)
    {F : Momentum → ℂ} (hF : HasSymbol (twist β (isotropicState N β) (basicRotation p q)
      (basicRotation p q) 0 0) 0 F) {d : ℕ} (hd : 2 ≤ d)
    (hs : ∃ᶠ z : ℕ × ℕ in atTop, stiffness β p q (side z.1) (side z.2) d ≤ ε) {k : Momentum}
    (hk : k ∈ interior (cube 3)) (h0 : k ≠ 0) :
    (F k).re ≤ ε + β * d ^ 2 * momentumSq k := by
  let K (x : Site) := major β ε d x -
    twist β (isotropicState N β) (basicRotation p q) (basicRotation p q) 0 0 x
  have hG : Reads (twist β (isotropicState N β) (basicRotation p q) (basicRotation p q) 0 0) F := by
    simpa only [phase_zero, one_mul] using reads_of_symbol hF
  have hr : Reads K fun k => majorSymbol β ε d k - F k := (reads_major β ε d).sub hG
  have hpos : IsPositive K := fun s c => by
    simp only [K, mul_sub, Finset.sum_sub_distrib]
    rw [sum_major, ← tableForm_lift, ← form_eq hpq, sub_nonneg]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨z, h1, h2⟩ := (hs.and_eventually (time_bound
      (fun _ a => FixedCenter.Large.Plane.torusCurvature_nonneg hβ.le hpq _ a)
      hβ hz hpq hd (extend s c) hδ)).exists
    have h3 := mul_le_mul_of_nonneg_right h1
      (FixedCenter.Large.Spectrum.energy_nonneg (extend s c))
    linarith only [h2, h3]
  have h := Ward.symbol_nonneg hr.integrable K hr.value hpos hk
    ((continuous_majorSymbol β ε d).continuousAt.sub (symbol_continuousAt hF hk h0))
  rw [Complex.sub_re] at h
  linarith only [h, majorSymbol_le (ε := ε) hβ.le (by omega : 0 < d) k]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
