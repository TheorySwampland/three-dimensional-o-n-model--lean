module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Score
import Mathlib.Tactic.NormNum

/-! Inverse moments of the outside radius under a bounded linear field, and the
size of the score, uniform-phase-diagram/center/smooth.md, lines 42–51. All
bounds are uniform in the regularization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity

variable {I : Type*} [DecidableEq I] {N : ℕ+} {i j a : Fin N} {t : I} {k : I → Fin N → ℝ}
  {ε B : ℝ}

def scoreBound (N : ℕ+) (B : ℝ) : ℝ :=
  ((N : ℕ) + 4) * ((N : ℕ) + 4 + 2 * B) + ((N : ℕ) + 12 + 4 * B) + ((N : ℕ) + 4 + 2 * B) * (2 * B)

omit [DecidableEq I] in
theorem abs_slope_le (hij : i ≠ j) (hB : 0 ≤ B) (hk : ∑ c, k t c ^ 2 ≤ B^2)
    (σ : I → Spin N) : |slope i j a k t σ| ≤ 2 * B := by
  have hr := abs_of_nonneg (radius_nonneg hij t σ)
  have h1 : |radius i j t σ * k t a| ≤ 1 * B := by
    rw [abs_mul, hr]
    exact mul_le_mul (radius_le_one t σ) (abs_field_le hB hk a) (abs_nonneg _) zero_le_one
  have h2 : |(σ t).val a * outer i j k t σ| ≤ 1 * B := by
    rw [abs_mul]
    exact mul_le_mul (abs_coord_le t a σ) (abs_outer_le hij hB hk σ) (abs_nonneg _) zero_le_one
  exact (abs_sub _ _).trans (by linarith only [h1, h2])

omit [DecidableEq I] in
theorem abs_bend_le (hij : i ≠ j) (hB : 0 ≤ B) (hk : ∑ c, k t c ^ 2 ≤ B^2)
    (σ : I → Spin N) : |bend i j a k t σ| ≤ 4 * B := by
  have hr := abs_of_nonneg (radius_nonneg hij t σ)
  have hu := abs_coord_le t a σ
  have hr1 := radius_le_one (i := i) (j := j) t σ
  have ho := abs_outer_le hij hB hk σ
  have hv := abs_field_le hB hk a
  have h1 : |(σ t).val a * radius i j t σ * k t a| ≤ 1 * 1 * B := by
    rw [abs_mul, abs_mul, hr]
    have := radius_nonneg hij t σ
    gcongr
  have h2 : |radius i j t σ * outer i j k t σ| ≤ 1 * B := by
    rw [abs_mul, hr]
    gcongr
  have h3 : |(σ t).val a ^ 2 * outer i j k t σ| ≤ 1 ^ 2 * B := by
    rw [abs_mul, abs_pow]
    gcongr
  rw [abs_le] at *
  unfold bend
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

omit [DecidableEq I] in
theorem abs_score_le (hij : i ≠ j) (hε : 0 < ε) (hB : 0 ≤ B) (hk : ∑ c, k t c ^ 2 ≤ B^2)
    (σ : I → Spin N) :
    |score ε i j a k t σ| ≤ scoreBound N B * inverse ε i j t σ ^ 2 := by
  have hN : (0:ℝ) ≤ (N : ℕ) := Nat.cast_nonneg _
  have hf := fraction_mem (t := t) hij hε σ
  have hr := radius_nonneg hij t σ
  have hr1 := radius_le_one (i := i) (j := j) t σ
  have hu := abs_coord_le t a σ
  have hs := abs_slope_le (a := a) hij hB hk σ
  have hb := abs_bend_le (a := a) hij hB hk σ
  have hq : |first ε i j a k t σ| ≤ (N : ℕ) + 4 + 2 * B := by
    have h1 : |(((N : ℕ) : ℝ) - 4 * fraction ε i j t σ) * (σ t).val a| ≤ ((N : ℕ) + 4) * 1 := by
      rw [abs_mul]
      refine mul_le_mul (abs_le.mpr ⟨?_, ?_⟩) hu (abs_nonneg _) (by linarith only [hN])
      · linarith only [hN, hf.2]
      · linarith only [hf.1]
    exact (abs_sub _ _).trans (by linarith only [h1, hs])
  have hq' : |second ε i j a k t σ| ≤ (N : ℕ) + 12 + 4 * B := by
    have h1 : |(((N : ℕ) : ℝ) - 4 * fraction ε i j t σ) * radius i j t σ| ≤ ((N : ℕ) + 4) * 1 := by
      rw [abs_mul, abs_of_nonneg hr]
      refine mul_le_mul (abs_le.mpr ⟨?_, ?_⟩) hr1 hr (by linarith only [hN])
      · linarith only [hN, hf.2]
      · linarith only [hf.1]
    have h2 : |8 * (σ t).val a ^ 2 * fraction ε i j t σ * (1 - fraction ε i j t σ)| ≤
        8 * 1 ^ 2 * 1 * 1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hf.1,
        abs_of_nonneg (sub_nonneg.mpr hf.2), abs_of_pos (by norm_num : (0:ℝ) < 8)]
      have hf' : 1 - fraction ε i j t σ ≤ 1 := by linarith only [hf.1]
      have := hf.2
      have := hf.1
      have := sub_nonneg.mpr hf.2
      gcongr
    have h3 := (abs_sub ((((N : ℕ) : ℝ) - 4 * fraction ε i j t σ) * radius i j t σ +
      8 * (σ t).val a ^ 2 * fraction ε i j t σ * (1 - fraction ε i j t σ)) (bend i j a k t σ))
    have h4 := abs_add_le (((((N : ℕ) : ℝ) - 4 * fraction ε i j t σ) * radius i j t σ))
      (8 * (σ t).val a ^ 2 * fraction ε i j t σ * (1 - fraction ε i j t σ))
    unfold second
    linarith only [h1, h2, h3, h4, hb]
  have h1 : |(((N : ℕ) : ℝ) - 2 - 4 * fraction ε i j t σ) * (σ t).val a *
      first ε i j a k t σ| ≤ ((N : ℕ) + 4) * 1 * ((N : ℕ) + 4 + 2 * B) := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul (mul_le_mul (abs_le.mpr ⟨?_, ?_⟩) hu (abs_nonneg _) ?_) hq
      (abs_nonneg _) ?_
    · have hN1 : (1:ℝ) ≤ (N : ℕ) := by exact_mod_cast Nat.succ_le_of_lt N.pos
      linarith only [hN1, hf.2]
    · linarith only [hf.1]
    · linarith only [hN]
    · linarith only [hN]
  have h2 : |first ε i j a k t σ * slope i j a k t σ| ≤ ((N : ℕ) + 4 + 2 * B) * (2 * B) := by
    rw [abs_mul]
    exact mul_le_mul hq hs (abs_nonneg _) (by linarith only [hN, hB])
  rw [score, abs_mul, abs_of_nonneg (sq_nonneg (inverse ε i j t σ)), mul_comm (scoreBound N B)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold scoreBound
  rw [abs_le] at *
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hq'.1, hq'.2]

variable [Fintype I]

omit [DecidableEq I] [Fintype I] in
theorem slope_pair_le (hij : i ≠ j) (hk : ∑ c, k t c ^ 2 ≤ B^2) (σ : I → Spin N) :
    (σ t).val i * slope i j i k t σ + (σ t).val j * slope i j j k t σ ≤
      1 + B^2 * radius i j t σ := by
  let u := (σ t).val i
  let v := (σ t).val j
  let r := radius i j t σ
  let y := outer i j k t σ
  have hr : 0 ≤ r := radius_nonneg hij t σ
  have he : r = 1 - u^2 - v^2 := rfl
  have hy : y^2 ≤ B^2 * r := outer_sq_le hij hk σ
  have hp : k t i ^ 2 + k t j ^ 2 ≤ B^2 := by
    refine le_trans ?_ hk
    have h := sum_outside hij (fun c => k t c ^ 2)
    have h0 : 0 ≤ ∑ c ∈ outside i j, k t c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h, h0]
  let x := u * k t i + v * k t j
  have hx : x^2 ≤ (1 - r) * B^2 := by
    have h1 : x^2 ≤ (u^2 + v^2) * (k t i ^ 2 + k t j ^ 2) := by
      have := sq_nonneg (u * k t j - v * k t i)
      unfold x
      linarith only [this]
    refine h1.trans ?_
    rw [he, show 1 - (1 - u^2 - v^2) = u^2 + v^2 by ring]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have h2 : r * x ≤ 1/2 + B^2 * r / 2 := by
    have h3 : (r * x)^2 ≤ B^2 * r := by
      have h4 : r * (1 - r) ≤ 1 := by linarith only [sq_nonneg r, sq_nonneg (r - 1)]
      calc (r * x)^2 = r^2 * x^2 := by ring
        _ ≤ r^2 * ((1 - r) * B^2) := mul_le_mul_of_nonneg_left hx (sq_nonneg r)
        _ = r * (1 - r) * (B^2 * r) := by ring
        _ ≤ 1 * (B^2 * r) := mul_le_mul_of_nonneg_right h4 (mul_nonneg (sq_nonneg B) hr)
        _ = B^2 * r := one_mul _
    linarith only [h3, sq_nonneg (r * x - 1)]
  have h5 : -((u^2 + v^2) * y) ≤ 1/2 + B^2 * r / 2 := by
    have h6 : 0 ≤ u^2 + v^2 := by positivity
    have h7 : u^2 + v^2 ≤ 1 := by linarith only [he, hr]
    have h8 : -y ≤ 1/2 + B^2 * r / 2 := by linarith only [hy, sq_nonneg (y + 1)]
    have h9 : 0 ≤ 1/2 + B^2 * r / 2 := by positivity
    calc -((u^2 + v^2) * y) = (u^2 + v^2) * (-y) := by ring
      _ ≤ (u^2 + v^2) * (1/2 + B^2 * r / 2) := mul_le_mul_of_nonneg_left h8 h6
      _ ≤ 1 * (1/2 + B^2 * r / 2) := mul_le_mul_of_nonneg_right h7 h9
      _ = _ := one_mul _
  have hs : (σ t).val i * slope i j i k t σ + (σ t).val j * slope i j j k t σ =
      r * x - (u^2 + v^2) * y := by
    unfold slope x
    ring
  rw [hs]
  linarith only [h2, h5]

/-- One step of the recursion for inverse moments. -/
theorem moment_step (hij : i ≠ j) (hε : 0 < ε) (hk : ∑ c, k t c ^ 2 ≤ B^2) (m : ℕ) :
    ((N : ℕ) - 5 - 2 * m) * mean (potential k) (fun σ => inverse ε i j t σ ^ (m+1)) ≤
      ((N : ℕ) + B^2) * mean (potential k) (fun σ => inverse ε i j t σ ^ m) := by
  have hH := continuous_potential k
  have hv := continuous_inverse (I := I) (t := t) hij hε
  have hr := continuous_fraction (I := I) (t := t) hij hε
  have hR := continuous_radius (I := I) i j t
  have hpow : Continuous fun σ => inverse ε i j t σ ^ (m+1) := hv.pow _
  let X (a : Fin N) (σ : I → Spin N) : ℝ := radius i j t σ * inverse ε i j t σ ^ (m+1) +
    (σ t).val a * ((m+1 : ℕ) * inverse ε i j t σ ^ m *
      (2 * (σ t).val a * fraction ε i j t σ * inverse ε i j t σ)) +
        (σ t).val a * inverse ε i j t σ ^ (m+1) * slope i j a k t σ
  let Y (a : Fin N) (σ : I → Spin N) : ℝ := (σ t).val a * ((σ t).val a * inverse ε i j t σ ^ (m+1))
  have hX (a) : Continuous (X a) := by
    have hu := continuous_coord (I := I) t a
    have hs := continuous_slope i j a k t
    fun_prop
  have hY (a) : Continuous (Y a) := by
    have hu := continuous_coord (I := I) t a
    fun_prop
  have hl (a) (ha : a = i ∨ a = j) : mean (potential k) (X a) =
      ((N : ℕ) - 2) * mean (potential k) (Y a) := by
    have hu := continuous_coord (I := I) t a
    have h1 : Lift i j a t (fun σ : I → Spin N => inverse ε i j t σ ^ (m+1)) _ :=
      (lift_inverse (t := t) hij ha hε).comp (f := fun x => x ^ (m+1))
        (f' := fun x => (m+1 : ℕ) * x ^ m)
        (fun σ => by simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (m+1) (inverse ε i j t σ))
        (continuous_const.mul (hv.pow m))
    exact mean_lift hij ha hH (hu.mul hpow) (lift_potential (t := t) (k := k) hij ha)
      ((lift_self hij ha).mul hu hpow h1)
  let G (σ : I → Spin N) : ℝ := ((N : ℕ) - 5 - 2 * m) * inverse ε i j t σ ^ (m+1) -
    ((N : ℕ) + B^2) * inverse ε i j t σ ^ m
  let Q (σ : I → Spin N) : ℝ := ((N : ℕ) - 2) * (Y i σ + Y j σ) - (X i σ + X j σ)
  have hG : Continuous G := (continuous_const.mul hpow).sub (continuous_const.mul (hv.pow m))
  have hYY : Continuous fun σ => Y i σ + Y j σ := (hY i).add (hY j)
  have hXX : Continuous fun σ => X i σ + X j σ := (hX i).add (hX j)
  have hQ : Continuous Q := (continuous_const.mul hYY).sub hXX
  have hle (σ : I → Spin N) : G σ ≤ Q σ := by
    let θ := inverse ε i j t σ
    let r := radius i j t σ
    have hθ : 0 < θ := inverse_pos hij hε σ
    have hf := fraction_mem (t := t) hij hε σ
    have hf' : fraction ε i j t σ = r * θ := rfl
    have hr0 : 0 ≤ r := radius_nonneg hij t σ
    have he : r = 1 - (σ t).val i ^ 2 - (σ t).val j ^ 2 := rfl
    have hs := slope_pair_le hij hk σ
    have hm : 0 ≤ θ ^ m := by positivity
    have hN : (1:ℝ) ≤ (N : ℕ) := by exact_mod_cast Nat.succ_le_of_lt N.pos
    have h1 : r * θ ^ (m+1) ≤ θ ^ m := by
      calc r * θ ^ (m+1) = (r * θ) * θ ^ m := by ring
        _ ≤ 1 * θ ^ m := mul_le_mul_of_nonneg_right hf.2 hm
        _ = θ ^ m := one_mul _
    have h2 : (1 - r) * (r * θ) * θ ^ (m+1) ≤ θ ^ (m+1) := by
      have h3 : (1 - r) * (r * θ) ≤ 1 := by
        have h4 := hf.1
        have h5 := hf.2
        rw [hf'] at h4 h5
        calc (1 - r) * (r * θ) ≤ 1 * (r * θ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hr0]) h4
          _ ≤ 1 := by rw [one_mul]; exact h5
      exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (one_mul _)
    have h6 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ θ ^ (m+1))
    have h7 := mul_le_mul_of_nonneg_left h1 (add_nonneg (by linarith only [hN]) (sq_nonneg B) :
      0 ≤ ((N : ℕ) : ℝ) + B^2)
    have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * (m+1))
    have e1 : X i σ + X j σ = 2 * (r * θ ^ (m+1)) + 2 * (m+1) * ((1 - r) * (r * θ) * θ ^ (m+1)) +
        θ ^ (m+1) * ((σ t).val i * slope i j i k t σ + (σ t).val j * slope i j j k t σ) := by
      have : 1 - r = (σ t).val i ^ 2 + (σ t).val j ^ 2 := by rw [he]; ring
      rw [this]
      simp only [X, hf']
      push_cast
      ring
    have e2 : Y i σ + Y j σ = (1 - r) * θ ^ (m+1) := by
      have : 1 - r = (σ t).val i ^ 2 + (σ t).val j ^ 2 := by rw [he]; ring
      rw [this]
      simp only [Y]
      ring
    simp only [G, Q, e1, e2]
    linarith only [h6, h7, h8]
  have h := mean_mono hH hG hQ hle
  have h1 : mean (potential k) Q = 0 := by
    have e := mean_sub (potential k) (F := fun σ => ((N : ℕ) - 2) * (Y i σ + Y j σ))
      (continuous_const.mul hYY) hXX hH
    rw [mean_const_mul, mean_add _ (hY i) (hY j) hH, mean_add _ (hX i) (hX j) hH,
      hl i (Or.inl rfl), hl j (Or.inr rfl)] at e
    exact e.trans (by ring)
  have h2 := mean_sub (potential k) (F := fun σ => ((N : ℕ) - 5 - 2 * m) * inverse ε i j t σ ^ (m+1))
    (G := fun σ => ((N : ℕ) + B^2) * inverse ε i j t σ ^ m) (continuous_const.mul hpow)
    (continuous_const.mul (hv.pow m)) hH
  rw [mean_const_mul, mean_const_mul] at h2
  exact sub_nonpos.mp (h2.symm.trans_le (h.trans_eq h1))

theorem moment_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hε : 0 < ε)
    (hk : ∑ c, k t c ^ 2 ≤ B^2) {m : ℕ} (hm : m ≤ 4) :
    mean (potential k) (fun σ => inverse ε i j t σ ^ m) ≤ ((N : ℕ) + B^2) ^ m := by
  induction m with
  | zero => simp only [pow_zero]; exact (mean_const (continuous_potential k) 1).le
  | succ m ih =>
    have h := moment_step hij hε hk m
    have hN' : (12:ℝ) ≤ (N : ℕ) := by exact_mod_cast hN
    have hm' : (m:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_succ_le_succ hm
    have h0 : 0 ≤ mean (potential k) (fun σ => inverse ε i j t σ ^ (m+1)) := by
      have hc : Continuous fun σ : I → Spin N => inverse ε i j t σ ^ (m+1) :=
        (continuous_inverse hij hε).pow _
      exact (mean_const (continuous_potential k) 0).symm.trans_le (mean_mono (continuous_potential k)
        continuous_const hc fun σ => pow_nonneg (inverse_pos hij hε σ).le _)
    have h1 : mean (potential k) (fun σ => inverse ε i j t σ ^ (m+1)) ≤
        ((N : ℕ) - 5 - 2 * m) * mean (potential k) (fun σ => inverse ε i j t σ ^ (m+1)) :=
      le_mul_of_one_le_left h0 (by linarith only [hN', hm'])
    rw [pow_succ']
    exact h1.trans (h.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (by positivity)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
