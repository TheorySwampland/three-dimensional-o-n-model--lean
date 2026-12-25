module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Rate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Row

/-! A slab can be read face by face at every strength up to one: the rate is slowed down by
the current row sums over dyadic layers, discovery/tilt/thin.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Report
open Growth

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The unit is large at the late records. -/
theorem late_unit (h : Setting β ν i j) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    Late i j ν η C₀ fun R => 1 ≤ R ∧ 4 ≤ unit i j ν R := by
  have p := profile h.state h.ne
  have hb := p.double_pos 1
  set b := double i j ν 1
  refine ⟨⌈(4 * C₀ ^ 2 / b ^ 2) ^ 2⌉₊ + 1, fun R hR hrec => ⟨by omega, ?_⟩⟩
  have hR₁ : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hR₀ : (0:ℝ) < R := by linarith
  have h1 : 4 * C₀ ^ 2 ≤ b ^ 2 * √R := by
    have h2 : (4 * C₀ ^ 2 / b ^ 2) ^ 2 ≤ R :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    have h3 := Real.le_sqrt_of_sq_le h2
    rwa [div_le_iff₀' (by positivity)] at h3
  have h4 := hrec 1 le_rfl (by omega)
  rw [Nat.cast_one, div_one] at h4
  have hC : C₀ ≠ 0 := fun hC => by
    rw [hC, zero_mul, zero_mul] at h4
    exact hb.not_ge h4
  have h5 := pow_le_pow_left₀ hb.le h4 2
  have h6 : ((R:ℝ) ^ (1 + η)) ^ 2 * √R ≤ (R:ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR₀.le, Real.sqrt_eq_rpow, ← Real.rpow_add hR₀,
      ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hR₁ ?_
    push_cast
    linarith
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < C₀ ^ 2)
  calc C₀ ^ 2 * 4 ≤ b ^ 2 * √R := by linarith
    _ ≤ (C₀ * (R:ℝ) ^ (1 + η) * double i j ν R) ^ 2 * √R := by gcongr
    _ = C₀ ^ 2 * double i j ν R ^ 2 * (((R:ℝ) ^ (1 + η)) ^ 2 * √R) := by ring
    _ ≤ C₀ ^ 2 * double i j ν R ^ 2 * (R:ℝ) ^ 3 := by gcongr
    _ = _ := by unfold unit; ring

open scoped Classical in
/-- The weight of a pair of sites in the rate: dyadic layers around the face. -/
def weight (S : Finset Site) (R : ℕ) (Y : ℝ) (x y : ↥S) : ℝ :=
  ∑ a ∈ Finset.range (Nat.log 2 R + 1), Y⁻¹ * √(2 ^ a) *
    if |((y.val 0 : ℤ) : ℝ) - x.val 0| ≤ ((2:ℝ) ^ a)⁻¹ * R then 1 else 0

theorem weight_nonneg {S : Finset Site} {R : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (x y : ↥S) :
    0 ≤ weight S R Y x y := Finset.sum_nonneg fun a _ => by split_ifs <;> positivity

open scoped Classical in
/-- A layer of any thickness is contained in a dyadic one. -/
theorem weight_ge {S : Finset Site} {R : ℕ} {Y : ℝ} (hY : 0 < Y) (hR : 1 ≤ R) {v : ℝ}
    (hv : 1/R ≤ v) (hv₁ : v ≤ 1) (x y : ↥S) :
    (if |((y.val 0 : ℤ) : ℝ) - x.val 0| ≤ v * R then (1:ℝ) else 0) ≤
      2 * v ^ (1/2 : ℝ) * Y * weight S R Y x y := by
  have hR₀ : (0:ℝ) < R := by exact_mod_cast hR
  have hv₀ : 0 < v := (by positivity : (0:ℝ) < 1/R).trans_le hv
  split_ifs with hy
  swap
  · exact mul_nonneg (by positivity) (weight_nonneg hY.le x y)
  have h1 : 1 ≤ ⌊1/v⌋₊ := (Nat.one_le_floor_iff _).mpr (by rwa [one_le_div hv₀])
  set a := Nat.log 2 ⌊1/v⌋₊
  have h2 : (2:ℝ) ^ a ≤ 1/v := le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    (Nat.floor_le (by positivity))
  have h3 : 1/v ≤ 2 * 2 ^ a := by
    refine (Nat.lt_floor_add_one _).le.trans ?_
    rw [mul_comm, ← pow_succ]
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by omega) ⌊1/v⌋₊
  have h4 : ⌊1/v⌋₊ ≤ R := Nat.floor_le_of_le (by
    rw [div_le_iff₀ hv₀]
    rwa [div_le_iff₀' hR₀] at hv)
  have ha : a ∈ Finset.range (Nat.log 2 R + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h4))
  have h5 : v ≤ ((2:ℝ) ^ a)⁻¹ := by
    rw [le_inv_comm₀ hv₀ (by positivity), ← one_div]
    exact h2
  have h6 : Y⁻¹ * √(2 ^ a) ≤ weight S R Y x y := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun a _ => ?_) ha)
    · rw [ite_eq_left (hy.trans (by gcongr)), mul_one]
    · split_ifs <;> positivity
  have h7 : 1 ≤ 2 * (√v * √(2 ^ a)) := by
    rw [← Real.sqrt_mul hv₀.le]
    have h8 : 1/2 ≤ v * 2 ^ a := by
      rw [div_le_iff₀ hv₀] at h3
      linarith
    have h9 : (1/2:ℝ) ≤ √(v * 2 ^ a) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  calc (1:ℝ) ≤ 2 * (√v * √(2 ^ a)) := h7
    _ = 2 * √v * Y * (Y⁻¹ * √(2 ^ a)) := by field_simp
    _ ≤ 2 * √v * Y * weight S R Y x y := by gcongr
    _ = _ := by rw [Real.sqrt_eq_rpow]

open scoped Classical in
/-- The weighted row sums without any report are bounded at a record. -/
theorem weight_sum (h : Setting β ν i j) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    ∃ D > 0, Late i j ν η C₀ fun R => ∀ S ⊆ slab 1 1 R, ∀ x : ↥S,
      1 + ∑ y, weight S R (unit i j ν R) x y *
        link ν.toMeasure (signal i j S x) (signal i j S y) ≤ D := by
  obtain ⟨C, hC, R₀, hc⟩ := row_layer h hη hη' C₀
  obtain ⟨R₁, hu⟩ := late_unit h hη hη' C₀
  set r : ℝ := (2:ℝ) ^ (-(2/5) : ℝ) with hr
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr₂ : 0 < 1 - r := by linarith
  refine ⟨1 + C * (2 / (1 - r)), by positivity, max R₀ R₁, fun R hR hrec S hS x => ?_⟩
  obtain ⟨hR₁, hY⟩ := hu R (le_of_max_le_right hR) hrec
  have hc := hc R (le_of_max_le_left hR) hrec
  set Y := unit i j ν R
  have hY₀ : 0 < Y := by linarith
  have hl (x y : Site) : 0 ≤ link ν.toMeasure (amp i j x) (amp i j y) := by
    rw [Source.link_amp h.state h.ne]
    have hN₃ : (3:ℝ) ≤ N := by exact_mod_cast h.lower
    exact mul_nonneg (div_nonneg (by linarith) (by linarith))
      ((profile h.state h.ne).double_charge_nonneg _)
  have h1 (a : ℕ) (ha : a ∈ Finset.range (Nat.log 2 R + 1)) :
      ∑ y : ↥S, (if |((y.val 0 : ℤ) : ℝ) - x.val 0| ≤ ((2:ℝ) ^ a)⁻¹ * R then (1:ℝ) else 0) *
        link ν.toMeasure (amp i j x) (amp i j y) ≤ C * Y * (((2:ℝ) ^ a)⁻¹) ^ (1 - 2 * η) := by
    have h2 : (2:ℝ) ^ a ≤ R := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp ha))).trans (Nat.pow_log_le_self 2 (by omega))
    refine le_trans ?_ (hc ((2:ℝ) ^ a)⁻¹ (by rw [one_div]; gcongr)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) x (hS x.property))
    rw [Finset.sum_coe_sort S fun y : Site => (if |((y 0 : ℤ) : ℝ) - x.val 0| ≤
      ((2:ℝ) ^ a)⁻¹ * R then (1:ℝ) else 0) * link ν.toMeasure (amp i j x) (amp i j y),
      Finset.sum_filter]
    simp only [ite_mul, one_mul, zero_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun y _ _ => by
      split_ifs
      · exact hl _ _
      · exact le_rfl
  have h3 (a : ℕ) : √((2:ℝ) ^ a) * (((2:ℝ) ^ a)⁻¹) ^ (1 - 2 * η) ≤ r ^ ((a - 0) + (0 - a)) := by
    have h4 : (0:ℝ) < 2 ^ a := by positivity
    rw [Real.sqrt_eq_rpow, Real.inv_rpow h4.le, ← Real.rpow_neg h4.le, ← Real.rpow_add h4, hr,
      show (a - 0) + (0 - a) = a by omega, ← Real.rpow_natCast ((2:ℝ) ^ (-(2/5) : ℝ)),
      ← Real.rpow_mul (by norm_num), mul_comm (-(2/5) : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  refine add_le_add le_rfl ?_
  simp only [weight, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ a ∈ Finset.range (Nat.log 2 R + 1), Y⁻¹ * √(2 ^ a) * ∑ y : ↥S,
        (if |((y.val 0 : ℤ) : ℝ) - x.val 0| ≤ ((2:ℝ) ^ a)⁻¹ * R then (1:ℝ) else 0) *
          link ν.toMeasure (amp i j x) (amp i j y) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    _ ≤ ∑ a ∈ Finset.range (Nat.log 2 R + 1), C * r ^ ((a - 0) + (0 - a)) := by
      refine Finset.sum_le_sum fun a ha => ?_
      refine (mul_le_mul_of_nonneg_left (h1 a ha) (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h3 a) hC.le)
      field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Face.sum_dist hr₀ hr₁ _ 0) hC.le

theorem slab_subset {s w : ℝ} (hs : s ≤ 1) (hw : w ≤ 1) (R : ℕ) : slab s w R ⊆ slab 1 1 R :=
  Finset.monotone_filter_right _ fun x _ hx => by
    have hR : (0:ℝ) ≤ R := Nat.cast_nonneg R
    exact ⟨hx.1, hx.2.1.trans (by gcongr), hx.2.2.1.trans (by gcongr),
      hx.2.2.2.trans (by gcongr)⟩

theorem faces_exist (h : Setting β ν i j) : FacesExist i j ν := by
  classical
  refine ⟨1/2, by norm_num, 1/20, by norm_num, fun η hη hη' C₀ => ?_⟩
  obtain ⟨D, hD, R₀, hd⟩ := weight_sum h hη hη' C₀
  obtain ⟨R₁, hu⟩ := late_unit h hη hη' C₀
  refine ⟨D⁻¹, by positivity, 2, max R₀ R₁, fun R hR hrec s w τ _ hs _ hw hτ hτ₁ m hm => ?_⟩
  obtain ⟨hR₁, hY⟩ := hu R (le_of_max_le_right hR) hrec
  have hd := hd R (le_of_max_le_left hR) hrec _ (slab_subset hs hw R)
  set Y := unit i j ν R
  have hY₀ : 0 < Y := by linarith
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hq := (signal_bounded h (slab s w R)).regular ν.toMeasure
  obtain ⟨K, step, hface, hphase⟩ := Face.exists_step (slab s w R) m
  obtain ⟨P, hP, hg, hrow, hmean⟩ := Face.exists_rate (u := τ / (Y * m)) hq
    (weight_nonneg hY₀.le) (fun P k x y ξ => signal_cov_nonneg h P k x y ξ) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) hD hd fun k => (step.symm k).1
  refine ⟨K, P, step, hm, fun x t => by simp [hP], hface, hphase, hg, fun k ξ v hv hv₁ => ?_,
    fun k => ?_⟩
  · have hv₀ : 0 < v := (by positivity : (0:ℝ) < 1/R).trans_le hv
    have hk : (step.symm k).1 = P.site k := (congrFun hP k).symm
    have hrow := hrow k ξ
    rw [hk] at hrow
    calc _ ≤ P.gain k ξ ^ 2 * m * ∑ y, 2 * v ^ (1/2 : ℝ) * Y * (weight (slab s w R) R Y
          (P.site k) y * P.cov (signal i j _) ν.toMeasure k (signal i j _ (P.site k))
            (signal i j _ y) ξ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          have h1 := mul_le_mul_of_nonneg_right (weight_ge hY₀ hR₁ hv hv₁ (P.site k) y)
            (signal_cov_nonneg h P k (P.site k) y ξ)
          rw [ite_mul, one_mul, zero_mul, mul_assoc] at h1
          exact h1
      _ = 2 * v ^ (1/2 : ℝ) * Y * m * (P.gain k ξ ^ 2 * ∑ y, weight (slab s w R) R Y
          (P.site k) y * P.cov (signal i j _) ν.toMeasure k (signal i j _ (P.site k))
            (signal i j _ y) ξ) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ 2 * v ^ (1/2 : ℝ) * Y * m * (τ / (Y * m)) :=
        mul_le_mul_of_nonneg_left hrow (by positivity)
      _ = _ := by field_simp
  · rw [mul_div_assoc]
    exact hmean k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
