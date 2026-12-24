module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sites outside the band. Their distance to every frontier is a fixed part of
the width of the band inside a larger box, and of the distance to the origin
outside this box. So every power of the inverse distance is summable with a
large negative power of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Mark (Axes)
open Color (shade)
open scoped Topology ENNReal

variable {N : ℕ+} {β C CD ε : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : SpinConfiguration N → ℝ} {x : Site} {q r M n : ℕ}
  {K : Site → SpinConfiguration N → ℝ} {w : Finset Site → ℝ} {η : SpinConfiguration N}
  {g : Site → SpinConfiguration N → Signs → ℝ} {b : ℝ}
  {Δ : Finset Site → Site → SpinConfiguration N → ℝ}

theorem norm_coordinate (x : Site) (i : Fin 3) : ((|x i| : ℤ) : ℝ) ≤ ‖x‖ := by
  rw [Int.cast_abs, ← Int.norm_eq_abs]
  exact norm_le_pi_norm x i

theorem exists_coordinate (hx : x ≠ 0) : ∃ i, ((|x i| : ℤ) : ℝ) = ‖x‖ := by
  by_contra! h
  have h1 := (pi_norm_lt_iff (norm_pos_iff.mpr hx)).mpr fun i => by
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact lt_of_le_of_ne (norm_coordinate x i) (h i)
  exact lt_irrefl _ h1

theorem weight_le_of_mem_box (h : x ∈ box M) : Twist.weight x ≤ M + 1 := by
  have h1 : ‖x‖ ≤ M := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mpr fun i => by
    rw [Int.norm_eq_abs]
    exact_mod_cast mem_box.mp h i
  rw [Twist.weight]
  linarith only [h1]

theorem outside_radius (h : x ∉ box (2 * M)) : ∃ (i : Fin 3) (r : ℕ), (M:ℤ) + r < |x i| ∧
    Twist.weight x ≤ 2 * ((r:ℝ) + 1) ∧ 2 * (M:ℝ) ≤ Twist.weight x := by
  have h0 : x ≠ 0 := by
    rintro rfl
    exact h (mem_box.mpr fun i => by simp)
  obtain ⟨i, hi⟩ := exists_coordinate h0
  have h1 : 2 * (M:ℤ) + 1 ≤ |x i| := by
    by_contra! hc
    refine h (mem_box.mpr fun j => ?_)
    have h2 : ((|x j| : ℤ) : ℝ) ≤ ((|x i| : ℤ) : ℝ) := (norm_coordinate x j).trans_eq hi.symm
    have h3 : |x j| ≤ |x i| := by exact_mod_cast h2
    push_cast
    omega
  have h4 : ((((|x i| - M - 1).toNat : ℕ) : ℤ) : ℝ) = |x i| - M - 1 := by
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have h5 : 2 * (M:ℝ) + 1 ≤ ((|x i| : ℤ) : ℝ) := by exact_mod_cast h1
  refine ⟨i, (|x i| - M - 1).toNat, by omega, ?_, ?_⟩
  · rw [Twist.weight, ← hi]
    push_cast at h4 h5 ⊢
    linarith only [h4, h5]
  · rw [Twist.weight, ← hi]
    linarith only [h5]

/-- A radius free of the frontier around every site outside the band. -/
theorem eventually_radius (hε : 0 < ε) {P q : ℕ} (hq : P + 21 ≤ q) : ∀ᶠ R : ℕ in atTop,
    ∀ w, IsMixture (extent R) (inset ε R) w → ∀ x ∉ band (extent R) (inset ε R), ∃ r : ℕ,
      (∀ S, w S ≠ 0 → Disjoint (frontier S) (cell x r)) ∧
        ((r:ℝ) + 1) ^ (-(q:ℝ)) ≤ (R:ℝ) ^ (-(P:ℝ)) * (Twist.weight x ^ 4)⁻¹ := by
  let c := ε / 8
  have hc : 0 < c := by positivity
  filter_upwards [eventually_extent_le, eventually_mul_le_extent 1, eventually_ge_atTop 16,
    eventually_ge_atTop ⌈1 / c⌉₊, eventually_ge_atTop ⌈81 / c ^ (P + 17)⌉₊]
    with R hM4 hMR h16 hRc hRP w hw x hx
  let M := extent R
  let n := inset ε R
  have hR16 : (16:ℝ) ≤ R := by exact_mod_cast h16
  have hR0 : (0:ℝ) < R := by linarith only [hR16]
  have hR1 : (1:ℝ) ≤ R := by linarith only [hR16]
  have hW : 0 < Twist.weight x := Twist.weight_pos x
  have hcR : 1 ≤ c * R := by
    have h := Nat.ceil_le.mp hRc
    rwa [div_le_iff₀ hc, mul_comm] at h
  have hconv {r : ℕ} (h : (R:ℝ) ^ P * Twist.weight x ^ 4 ≤ ((r:ℝ) + 1) ^ q) :
      ((r:ℝ) + 1) ^ (-(q:ℝ)) ≤ (R:ℝ) ^ (-(P:ℝ)) * (Twist.weight x ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hR0.le, Real.rpow_natCast, Real.rpow_natCast,
      ← mul_inv]
    exact inv_anti₀ (by positivity) h
  by_cases hb : x ∈ box (2 * M)
  · have hn : 8 * (c * R) ≤ n := by
      have h := le_inset ε R
      change _ ≤ (n:ℝ) at h
      simp only [c]
      linarith only [h]
    have hn8 : 8 ≤ n := by
      have h : (8:ℝ) ≤ n := by linarith only [hn, hcR]
      exact_mod_cast h
    refine ⟨(n-5)/4, fun S hS => hw.disjoint_of_notMem_band hS (by omega) hx, hconv ?_⟩
    have hr : c * R ≤ (((n-5)/4 : ℕ) : ℝ) + 1 := by
      have h : n ≤ 8 * ((n-5)/4 + 1) := by omega
      have h' : (n:ℝ) ≤ 8 * ((((n-5)/4 : ℕ) : ℝ) + 1) := by exact_mod_cast h
      linarith only [hn, h']
    have h1 : Twist.weight x ≤ 3 * (R:ℝ) ^ 4 := by
      have h := weight_le_of_mem_box hb
      push_cast at h
      have h2 : (1:ℝ) ≤ (R:ℝ) ^ 4 := one_le_pow₀ hR1
      change (M:ℝ) ≤ _ at hM4
      linarith only [h, h2, hM4]
    calc (R:ℝ) ^ P * Twist.weight x ^ 4 ≤ (R:ℝ) ^ P * (3 * (R:ℝ) ^ 4) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le h1 4) (by positivity)
      _ = 81 * (R:ℝ) ^ (P + 16) := by ring
      _ ≤ (c ^ (P + 17) * R) * (R:ℝ) ^ (P + 16) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h := Nat.ceil_le.mp hRP
          rwa [div_le_iff₀ (by positivity), mul_comm] at h
      _ = (c * R) ^ (P + 17) := by rw [mul_pow, pow_succ (R:ℝ) (P+16)]; ring
      _ ≤ (c * R) ^ q := pow_le_pow_right₀ hcR (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hr q
  · obtain ⟨i, r, h1, h2, h3⟩ := outside_radius hb
    refine ⟨r, fun S hS => (hw.disjoint_of_notMem_box hS h1).mono_left (frontier_subset S), hconv ?_⟩
    have hMR' : (R:ℝ) ≤ M := by simpa using hMR
    have h4 : (R:ℝ) ≤ Twist.weight x / 2 := by linarith only [h3, hMR']
    obtain ⟨k, rfl⟩ : ∃ k, q = 4 + (P + 1) + k := ⟨q - (4 + (P+1)), by omega⟩
    have h5 : (1:ℝ) ≤ Twist.weight x / 2 := hR1.trans h4
    calc (R:ℝ) ^ P * Twist.weight x ^ 4 = (Twist.weight x / 2) ^ 4 * ((R:ℝ) ^ P * 16) := by ring
      _ ≤ (Twist.weight x / 2) ^ 4 * ((R:ℝ) ^ P * R) := by gcongr
      _ = (Twist.weight x / 2) ^ 4 * (R:ℝ) ^ (P + 1) := by rw [pow_succ (R:ℝ) P]
      _ ≤ (Twist.weight x / 2) ^ 4 * (Twist.weight x / 2) ^ (P + 1) := by gcongr
      _ ≤ (Twist.weight x / 2) ^ 4 * (Twist.weight x / 2) ^ (P + 1) * (Twist.weight x / 2) ^ k :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ h5)
      _ = (Twist.weight x / 2) ^ (4 + (P + 1) + k) := by
          rw [pow_add _ (4 + (P + 1)) k, pow_add _ 4 (P + 1)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [h2]) _

/-- The derivative at a site far from every frontier. -/
theorem IsSetting.abs_respond_far (h : IsSetting ν CD M n w F Δ) (hg : IsReading g b)
    (hs : IsSignBound β E q C K η) (hC : 0 ≤ C) (hK : ∀ x η, 1 ≤ K x η) {B : ℝ} (hB : ∀ σ, |F σ| ≤ B) {r : ℕ}
    (hr : ∀ S, w S ≠ 0 → Disjoint (frontier S) (cell x r)) :
    |respond β E g (rough β ν M w F) (blend M w Δ) x η| ≤
      b * C * ((r:ℝ) + 1) ^ (-(q:ℝ)) * B * K x η := by
  have hK0 : 0 ≤ K x η := zero_le_one.trans (hK x η)
  have hc : 0 ≤ b * C * ((r:ℝ) + 1) ^ (-(q:ℝ)) * K x η :=
    mul_nonneg (mul_nonneg (mul_nonneg hg.pos.le hC)
      (Real.rpow_nonneg (by positivity) _)) hK0
  have hS (S : Finset Site) (hS : S ∈ live M w) :
      |w S * respond β E g (predict β ν S F) (Δ S) x η| ≤
        w S * (b * C * ((r:ℝ) + 1) ^ (-(q:ℝ)) * B * K x η) := by
    have hw := h.mixture.nonneg S
    have hd := hr S (ne_zero_of_live hS)
    rw [abs_mul, abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_left ?_ hw
    have hx : x ∉ frontier S := fun hc => Finset.disjoint_left.mp hd hc (self_mem_cell x r)
    have e : respond β E g (predict β ν S F) (Δ S) x η =
        signCov β E η (lift E (predict β ν S F) η) (g x η) := by
      rw [respond]
      simp only [(h.loose S (h.live_subset hS)).zero x hx, mul_zero, integral_zero, zero_add]
    rw [e]
    refine (hs.far_le hg (dependsOn_predict β ν S F) hd).trans ?_
    have h1 := root_le (β := β) (E := E) (abs_predict_le (β := β) (ν := ν) (S := S)
      h.continuous hB) η
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    linarith only [h2]
  rw [h.respond_rough hg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hS).trans_eq ?_)
  rw [← Finset.sum_mul, sum_live_one h.mixture, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
