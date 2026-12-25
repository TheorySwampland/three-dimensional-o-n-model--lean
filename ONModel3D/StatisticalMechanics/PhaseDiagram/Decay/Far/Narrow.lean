module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Newton
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Reflected
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Result

/-! The reflected square of two equal legs at the origin and one Laplace window has the
order of the square of the second charge, large-charge/tensorhardy.md (8), (9), when the
infrared amplitude has a positive limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Growth (table triple)
open Duration (Window)
open Ratio (fork wave sixfold relative Steady Narrow)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- One table with two double labels at the distance `32 R` and two ordinary labels at a
distance between `R / 2` and `4 R` from them. The letters `g` are axial values. -/
theorem table_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {C d g₁ g₂ : ℝ} (hC : 0 ≤ C)
    (hd : 0 ≤ d) {R r : ℕ} (k : Fin 3) {s : ℤ} (hs : s.natAbs = 32 * R) (hr : r ≤ 32 * R)
    (hg₁ : axial i j ν r ≤ g₁) (hg₂ : axial i j ν (16 * R) ≤ g₂)
    (hdd : double i j ν (32 * R) ≤ d)
    (hchain : ∀ x u v : Site, r ≤ radius (u - x) → r ≤ radius (v - x) →
      triple i j ν x u v ≤ C * d * √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x))))
    {y y' : Site} (hy : r ≤ radius y) (hy₂ : radius y ≤ 4 * R) (hy' : r ≤ radius y')
    (hy₂' : radius y' ≤ 4 * R) :
    table i j ν {0, 0, (Normal.axis k).mirror s y'}
        {y, (Normal.axis k).mirror s 0, (Normal.axis k).mirror s 0} * axial i j ν (32 * R) ≤
      2 * d ^ 2 * ((C ^ 2 * g₁ + 2 * g₂) * axial i j ν (32 * R) + 2 * g₁ ^ 2) := by
  set t := (Normal.axis k).mirror s 0 with ht
  set x' := (Normal.axis k).mirror s y' with hx'
  set g := axial i j ν (32 * R) with hg
  have anti := Growth.axial_anti h hij
  have hg0 : 0 ≤ g := (Growth.axial_pos h hij _).le
  have hg10 : 0 ≤ g₁ := (Growth.axial_pos h hij _).le.trans hg₁
  have hrt : radius t = 32 * R := by
    refine le_antisymm (Growth.radius_le_iff.mpr fun l => ?_) ?_
    · rw [ht, mirror_zero, Pi.single_apply]
      split_ifs <;> simp [hs]
    · have e : t k = s := by rw [ht, mirror_zero, Pi.single_eq_same]
      have := Growth.coord_le t k
      rwa [e, hs] at this
  have hct : charge i j 1 ν (t - 0) = g := by
    rw [sub_zero, ht, mirror_zero, Growth.charge_single h, hs, hg, axial]
  have hle (x : Site) {m : ℕ} (hm : m ≤ radius x) : charge i j 1 ν x ≤ axial i j ν m :=
    (Growth.charge_le_axis h hij one_ne_zero x).trans (anti hm)
  have hn (x : Site) : 0 ≤ charge i j 1 ν x := Growth.charge_nonneg h hij 1 x
  -- the two triples
  have h1 : triple i j ν 0 y t ≤ C * d * √(g₁ * g) := by
    refine (hchain 0 y t (by simpa using hy) (by rw [sub_zero, hrt]; exact hr)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    rw [sub_zero, sub_zero, hrt]
    exact mul_le_mul_of_nonneg_right ((anti hy).trans hg₁) hg0
  have h2 : triple i j ν t x' 0 ≤ C * d * √(g₁ * g) := by
    have e1 : radius (x' - t) = radius y' := radius_image k s y'
    have e2 : radius (0 - t) = 32 * R := by rw [zero_sub, Growth.radius_neg, hrt]
    refine (hchain t x' 0 (by rw [e1]; exact hy') (by rw [e2]; exact hr)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right ((anti hy').trans hg₁) hg0
  have hnt (x u v : Site) : 0 ≤ triple i j ν x u v := Growth.Chain.table_nonneg hij h _ _
  have h3 : triple i j ν 0 y t * triple i j ν t x' 0 ≤ C ^ 2 * d ^ 2 * (g₁ * g) := by
    refine (mul_le_mul h1 h2 (hnt _ _ _) (by positivity)).trans (le_of_eq ?_)
    have := Real.mul_self_sqrt (mul_nonneg hg10 hg0)
    linear_combination C ^ 2 * d ^ 2 * this
  -- the double pair
  have h4 : charge i j 2 ν (t - 0) ≤ d ^ 2 := by
    rw [sub_zero, ht, mirror_zero, Growth.charge_single h, hs, ← Growth.double_sq h hij]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdd 2
  -- the four ordinary labels
  have h5 : table i j ν {x', 0} {y, t} ≤ 2 * (g₂ * g + g₁ ^ 2) := by
    refine (Ratio.four_le h hij (Product.exchange hij h) x' 0 y t).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · rw [hct]
      exact mul_le_mul_of_nonneg_right ((hle _ (image_far k (by omega) hy₂' hy₂)).trans hg₂) hg0
    · rw [sq, sub_zero]
      refine mul_le_mul ((hle _ ?_).trans hg₁) ((hle y hy).trans hg₁) (hn _) hg10
      rw [Growth.radius_comm, radius_image k s y']
      exact hy'
  have h6 := Ratio.six_le h hij (Product.exchange hij h) 0 t y x'
  rw [hct] at h6
  have h7 : charge i j 2 ν (t - 0) * table i j ν {x', 0} {y, t} ≤
      d ^ 2 * (2 * (g₂ * g + g₁ ^ 2)) :=
    mul_le_mul h4 h5 (Growth.Chain.table_nonneg hij h _ _) (by positivity)
  refine h6.trans ?_
  linarith

/-- The axial values at the scales used below. -/
structure IsScale (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (A : ℝ) (n : ℕ) :
    Prop where
  near : axial i j ν (2 ^ (n + 6)) ≤ 4 * A / 2 ^ (n + 7)
  middle : axial i j ν (16 * 2 ^ (n + 7)) ≤ A / 2 ^ (n + 7)
  lower : A / (64 * 2 ^ (n + 7)) ≤ axial i j ν (32 * 2 ^ (n + 7))
  small : axial i j ν (2 ^ n) ≤ 256 * A / 2 ^ (n + 7)
  double : axial i j ν (2 ^ (n + 6) / 16) ≤ 64 * axial i j ν (2 ^ (n + 6))

theorem eventually_scale {A : ℝ} (hA : 0 < A)
    (ha : Tendsto (fun R : ℕ => (R:ℝ) * axial i j ν R) atTop (𝓝 A)) :
    ∀ᶠ n : ℕ in atTop, IsScale i j ν A n := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((ha.eventually (lt_mem_nhds (half_lt_self hA))).and
    (ha.eventually (gt_mem_nhds (by linarith : A < 2 * A))))
  filter_upwards [eventually_ge_atTop R₀] with n hn
  have hR0 : R₀ ≤ 2 ^ n := hn.trans Nat.lt_two_pow_self.le
  set R : ℝ := 2 ^ (n + 7) with hR
  have hRp : 0 < R := by positivity
  have hlow {m : ℕ} (hm : n ≤ m) : A / 2 < 2 ^ m * axial i j ν (2 ^ m) := by
    have := (hR₀ (2 ^ m) (hR0.trans (Nat.pow_le_pow_right two_pos hm))).1
    push_cast at this; exact this
  have hup {m : ℕ} (hm : n ≤ m) : 2 ^ m * axial i j ν (2 ^ m) < 2 * A := by
    have := (hR₀ (2 ^ m) (hR0.trans (Nat.pow_le_pow_right two_pos hm))).2
    push_cast at this; exact this
  have e (l : ℕ) : (2:ℝ) ^ (n + l) = 2 ^ n * 2 ^ l := pow_add 2 n l
  have hq : (0:ℝ) < 2 ^ n := by positivity
  have hRn : R = 2 ^ n * 128 := by rw [hR, e]; norm_num
  have g1 : axial i j ν (2 ^ (n + 6)) ≤ 4 * A / R := by
    have := hup (m := n + 6) (by omega)
    rw [e] at this
    rw [le_div_iff₀ hRp, hRn]; linarith
  have g2 : axial i j ν (16 * 2 ^ (n + 7)) ≤ A / R := by
    have := hup (m := n + 11) (by omega)
    rw [show 16 * 2 ^ (n + 7) = 2 ^ (n + 11) by rw [pow_add, pow_add]; ring]
    rw [e] at this
    rw [le_div_iff₀ hRp, hRn]; linarith
  have g3 : A / (64 * R) ≤ axial i j ν (32 * 2 ^ (n + 7)) := by
    have := hlow (m := n + 12) (by omega)
    rw [show 32 * 2 ^ (n + 7) = 2 ^ (n + 12) by rw [pow_add, pow_add]; ring]
    rw [e] at this
    rw [div_le_iff₀ (by positivity), hRn]; linarith
  have g4 : axial i j ν (2 ^ n) ≤ 256 * A / R := by
    have := hup (m := n) le_rfl
    rw [le_div_iff₀ hRp, hRn]; linarith
  have g5 : axial i j ν (2 ^ (n + 6) / 16) ≤ 64 * axial i j ν (2 ^ (n + 6)) := by
    have h3 := hup (m := n + 2) (by omega)
    have h4 := hlow (m := n + 6) (by omega)
    rw [show 2 ^ (n + 6) / 16 = 2 ^ (n + 2) from
      Nat.div_eq_of_eq_mul_left (by norm_num) (by rw [pow_add, pow_add]; ring)]
    rw [e] at h3 h4
    nlinarith
  exact ⟨g1, g2, g3, g4, g5⟩

theorem absorb {T g x d C : ℝ} (hg : 0 < g) (hx : 0 ≤ x) (hgx : x ≤ 64 * g)
    (h : T * g ≤ 2 * d ^ 2 * ((C ^ 2 * (4 * x) + 2 * x) * g + 2 * (4 * x) ^ 2)) :
    T ≤ 2 * d ^ 2 * x * (4 * C ^ 2 + 2 + 2048) := by
  refine le_of_mul_le_mul_right (h.trans ?_) hg
  have h1 : 2 * (4 * x) ^ 2 ≤ 2048 * x * g := by nlinarith
  calc _ ≤ 2 * d ^ 2 * ((C ^ 2 * (4 * x) + 2 * x) * g + 2048 * x * g) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)
    _ = _ := by ring

/-- The reflected square in one plane, for a window at the scale `n + 7`. -/
theorem echo_window (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {A C C' M : ℝ} (hA : 0 < A)
    (hC' : C ≤ C') (hC0 : 0 ≤ C')
    (hC : ∀ r : ℕ, 64 ≤ r → axial i j ν (r / 16) ≤ 64 * axial i j ν r →
      ∀ x u v : Site, r ≤ radius (u - x) → r ≤ radius (v - x) →
        triple i j ν x u v ≤ C * double i j ν (r / 64) *
          √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x))))
    {n : ℕ} {f : Window}
    (hrange : ∀ y ∈ f.support, 2 ^ (n + 6) ≤ radius y ∧ radius y ≤ 4 * 2 ^ (n + 7))
    (hmass : ∑ y ∈ f.support, |f y| ≤ M * 2 ^ (n + 7))
    (hn : IsScale i j ν A n) (k : Fin 3) (s : ℤ) (hs : s.natAbs = 32 * 2 ^ (n + 7)) :
    Ratio.echo ν (prong i j f) (.axis k) s ≤ (M * 2 ^ (n + 7)) ^ 2 *
      (2 * double i j ν (2 ^ n) ^ 2 * (A / 2 ^ (n + 7)) * (4 * C' ^ 2 + 2 + 2048)) := by
  obtain ⟨g1, g2, g3, -, g5⟩ := hn
  set R : ℝ := 2 ^ (n + 7) with hR
  have hRp : 0 < R := by positivity
  set d := double i j ν (2 ^ n) with hd
  set K := 4 * C' ^ 2 + 2 + 2048 with hK
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hdiv : 2 ^ (n + 6) / 64 = 2 ^ n :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by rw [pow_add]; ring)
  have hchain (x u v : Site) (hu : 2 ^ (n + 6) ≤ radius (u - x)) (hv : 2 ^ (n + 6) ≤ radius (v - x)) :
      triple i j ν x u v ≤ C' * d * √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x))) := by
    have h3 := hC (2 ^ (n + 6)) ((by norm_num : 64 = 2 ^ 6).le.trans
      (Nat.pow_le_pow_right two_pos (by omega))) g5 x u v hu hv
    rw [hdiv] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hd0)
      (Real.sqrt_nonneg _))
  -- one table
  have hT : Ratio.echo ν (prong i j f) (.axis k) s ≤
      (M * R) ^ 2 * (2 * d ^ 2 * (A / R) * K) := by
    refine echo_prong_le (by positivity) hmass (fun y y' => Growth.Chain.table_nonneg hij h _ _) ?_
    · intro y hy y' hy'
      have g1' : axial i j ν (2 ^ (n + 6)) ≤ 4 * (A / R) := by rw [← mul_div_assoc]; exact g1
      have g3' : A / R ≤ 64 * axial i j ν (32 * 2 ^ (n + 7)) := by
        rw [div_le_iff₀ (by positivity)] at g3 ⊢
        linarith
      have h3 := table_le h hij (C := C') (d := d) (r := 2 ^ (n + 6)) hC0 hd0 k hs
        (by rw [pow_succ 2 (n + 6)]; omega) g1' g2
        (Current.double_antitone h hij (by rw [pow_add]; omega)) hchain (hrange y hy).1 (hrange y hy).2
        (hrange y' hy').1 (hrange y' hy').2
      exact absorb (Growth.axial_pos h hij _) (by positivity) g3' h3
  exact hT

/-- The reflected square of the fork in one plane. -/
theorem echo_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {A C C' M : ℝ} (hA : 0 < A)
    (hC' : C ≤ C') (hC0 : 0 ≤ C')
    (hC : ∀ r : ℕ, 64 ≤ r → axial i j ν (r / 16) ≤ 64 * axial i j ν r →
      ∀ x u v : Site, r ≤ radius (u - x) → r ≤ radius (v - x) →
        triple i j ν x u v ≤ C * double i j ν (r / 64) *
          √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x))))
    (hmass : ∀ b : ℕ, ∑ y ∈ box (2 ^ (b + 2)), |wave b y| ≤ M * 2 ^ b) {n : ℕ}
    (hn : IsScale i j ν A n) (k : Fin 3) (s : ℤ) (hs : s.natAbs = 32 * 2 ^ (n + 7)) :
    Ratio.echo ν (fork i j (n + 7)) (.axis k) s ≤ (M * 2 ^ (n + 7)) ^ 2 *
      (2 * double i j ν (2 ^ n) ^ 2 * (A / 2 ^ (n + 7)) * (4 * C' ^ 2 + 2 + 2048)) := by
  have e (l : ℕ) : (2:ℝ) ^ (n + l) = 2 ^ n * 2 ^ l := pow_add 2 n l
  have hrange (y : Site) (hy : y ∈ (wave (n + 7)).support) :
      2 ^ (n + 6) ≤ radius y ∧ radius y ≤ 4 * 2 ^ (n + 7) := by
    have hy0 := Finsupp.mem_support_iff.mp hy
    constructor
    · by_contra hlt
      have h3 : ‖y‖ ≤ (2:ℝ) ^ (n + 7) / 2 := by
        rw [← Growth.radius_cast]
        have : (radius y : ℝ) ≤ ((2 ^ (n + 6) : ℕ) : ℝ) := by exact_mod_cast (not_le.mp hlt).le
        push_cast at this
        rw [e] at this ⊢
        linarith
      rw [Ratio.wave_apply, Ratio.lap_zero (by omega) h3, ite_self] at hy0
      exact hy0 rfl
    · have hb : y ∈ box (2 ^ (n + 7 + 2)) := by
        by_contra hb
        exact hy0 (by rw [Ratio.wave_apply, ite_eq_right hb])
      have h3 := QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius_le.mpr hb
      rwa [show 2 ^ (n + 7 + 2) = 4 * 2 ^ (n + 7) by rw [pow_add _ (n + 7)]; ring] at h3
  refine echo_window h hij hA hC' hC0 hC hrange ?_ hn k s hs
  refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _).trans (hmass (n + 7))
  intro y hy
  by_contra hb
  exact Finsupp.mem_support_iff.mp hy (by rw [Ratio.wave_apply, ite_eq_right hb])

/-- The reflected square of two legs at the origin and one opposite window, in units of the
second charge. -/
theorem narrow_window (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (ha : Ratio.Far.Amplitude i j ν) (hu : Steady i j ν) (M : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a : ℕ in atTop,
      ∀ f : Window, (∀ y ∈ f.support, 2 ^ a ≤ 2 * radius y ∧ radius y ≤ 4 * 2 ^ a) →
        ∑ y ∈ f.support, |f y| ≤ M * 2 ^ a →
          sixfold ν (prong i j f) (2 ^ (a + 4)) ≤ K * relative i j ν a ^ 2 := by
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨C, hC⟩ := (Product.reflected hij h).chain 64
  have hpos := Ratio.relative_pos h hij
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((Ratio.near_tendsto hpos hu 7).eventually (lt_mem_nhds (by norm_num : (1:ℝ) / 2 < 1)))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (eventually_scale hA ha)
  set C' := max C 0
  set K := 4 * C' ^ 2 + 2 + 2048 with hK
  refine ⟨192 * M ^ 2 * A * K * (8 * 65536 * A ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (n₀ + 7), eventually_ge_atTop (n₁ + 7)] with a h1 h2 f hf hmass
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 7 ≤ a by omega)
  have hsc := hn₁ n (by omega)
  have hT := echo_window h hij hA (le_max_left C 0) (le_max_right C 0) hC (fun y hy => by
    obtain ⟨h3, h4⟩ := hf y hy
    rw [show n + 7 = n + 6 + 1 from rfl, pow_succ] at h3
    exact ⟨by omega, h4⟩) hmass hsc
  have g4 := hsc.small
  set R : ℝ := 2 ^ (n + 7) with hR
  have hRp : 0 < R := by positivity
  set d := double i j ν (2 ^ n) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hsix : sixfold ν (prong i j f) (2 ^ (n + 7 + 4)) ≤ 192 * M ^ 2 * A * K * (d * R) ^ 2 := by
    have hD : ((2 ^ (n + 7 + 4) : ℕ) : ℝ) = 16 * R := by push_cast; rw [hR, pow_add, pow_add]; ring
    have hDz : (2 * ((2 ^ (n + 7 + 4) : ℕ) : ℤ)).natAbs = 32 * 2 ^ (n + 7) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add 2 (n + 7) 4]; norm_num; ring
    rw [sixfold, hD]
    calc _ ≤ 16 * R * ∑ _k : Fin 3, 2 * ((M * R) ^ 2 * (2 * d ^ 2 * (A / R) * K)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
          rw [two_mul ((M * R) ^ 2 * _)]
          exact add_le_add (hT k _ hDz) (hT k _ (by rw [Int.natAbs_neg, hDz]))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
  refine hsix.trans ?_
  rw [mul_assoc (192 * M ^ 2 * A * K)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the second charge at a slightly smaller scale
  have hrel : relative i j ν n ≤ 2 * relative i j ν (n + 7) := by
    have := (div_lt_div_iff₀ two_pos (hpos n)).mp (hn₀ n (by omega))
    linarith
  have hdr : d = relative i j ν n * (√2 * axial i j ν (2 ^ n)) :=
    (div_mul_cancel₀ _ (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _)).ne').symm
  have h5 : d * R ≤ 2 * relative i j ν (n + 7) * (√2 * (256 * A)) := by
    rw [hdr, mul_assoc]
    refine mul_le_mul hrel ?_ (by have := Growth.axial_pos h hij (2 ^ n); positivity)
      (by have := hpos (n + 7); positivity)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (le_div_iff₀ hRp).mp g4
  refine (pow_le_pow_left₀ (by positivity) h5 2).trans (le_of_eq ?_)
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination 4 * relative i j ν (n + 7) ^ 2 * (256 * A) ^ 2 * this

/-- The reflected square of the fork in units of the second charge. -/
theorem narrow (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (ha : Ratio.Far.Amplitude i j ν) (hu : Steady i j ν) : Narrow i j ν := by
  obtain ⟨M, -, hmass⟩ := Ratio.Far.wave_mass
  obtain ⟨K, -, hK⟩ := narrow_window h hij ha hu M
  refine ⟨K, 0, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 4] with a h1 ha4
  have hb (y : Site) (hy : y ∈ (wave a).support) : y ∈ box (2 ^ (a + 2)) := by
    by_contra hb
    exact Finsupp.mem_support_iff.mp hy (by rw [Ratio.wave_apply, ite_eq_right hb])
  refine h1 (wave a) (fun y hy => ⟨?_, ?_⟩)
    ((sum_le_sum_of_subset_of_nonneg hb fun _ _ _ => abs_nonneg _).trans (hmass a))
  · by_contra hlt
    refine Finsupp.mem_support_iff.mp hy ?_
    have h3 : ‖y‖ ≤ (2:ℝ) ^ a / 2 := by
      rw [← Growth.radius_cast]
      have : (2 * radius y : ℝ) ≤ 2 ^ a := by exact_mod_cast (not_le.mp hlt).le
      linarith
    rw [Ratio.wave_apply, Ratio.lap_zero ha4 h3, ite_self]
  · have h3 := QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius_le.mpr (hb y hy)
    rwa [show 2 ^ (a + 2) = 4 * 2 ^ a by rw [pow_add]; ring] at h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
