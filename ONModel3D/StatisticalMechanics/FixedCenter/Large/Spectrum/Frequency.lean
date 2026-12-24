module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Plancherel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity

/-! The variance of the time current for a slowly varying table. Frequencies
outside a transverse square are paid for by translations up to the inverse
side of the square, center/frequency.md, lines 80–97. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

section Average

variable {m q : ℕ}

theorem sum_cos (θ : ℝ) (q : ℕ) :
    2 * Real.sin (θ/2) * ∑ h ∈ Finset.range q, Real.cos (θ * (h+1)) =
      Real.sin (θ * (q + 1/2)) - Real.sin (θ/2) := by
  induction q with
  | zero =>
      rw [Finset.sum_range_zero,Nat.cast_zero,zero_add,mul_zero,mul_one_div,sub_self]
  | succ q ih =>
      rw [Finset.sum_range_succ,mul_add,ih]
      have h := Real.sin_sub_sin (θ * ((q+1 : ℕ) + 1/2)) (θ * (q + 1/2))
      have h1 : (θ * ((q+1 : ℕ) + 1/2) - θ * (q + 1/2)) / 2 = θ/2 := by push_cast; ring
      have h2 : (θ * ((q+1 : ℕ) + 1/2) + θ * (q + 1/2)) / 2 = θ * (q+1) := by push_cast; ring
      rw [h1,h2] at h
      linarith only [h]

theorem sum_cos_le {θ : ℝ} (hq : 0 < q) (h1 : Real.pi / q ≤ θ) (h2 : θ ≤ Real.pi) :
    ∑ h ∈ Finset.range q, Real.cos (θ * (h+1)) ≤ q / 2 := by
  have hp := Real.pi_pos
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hθ : 0 < θ := (div_pos hp hq').trans_le h1
  have hs : 1 / q ≤ Real.sin (θ/2) := by
    have h := Real.mul_le_sin (x := θ/2) (by linarith) (by linarith)
    refine le_trans ?_ h
    rw [div_le_iff₀ hq'] at h1
    rw [div_le_iff₀ hq']
    have : 2 / Real.pi * (θ/2) * q = θ * q / Real.pi := by ring
    rw [this,le_div_iff₀ hp]
    linarith only [h1]
  have hs0 : 0 < Real.sin (θ/2) := (div_pos one_pos hq').trans_le hs
  have hc := sum_cos θ q
  have hb : 2 * Real.sin (θ/2) * ∑ h ∈ Finset.range q, Real.cos (θ * (h+1)) ≤ 1 := by
    rw [hc]
    linarith only [Real.sin_le_one (θ * (q + 1/2)),hs0]
  have hone : 1 ≤ q * Real.sin (θ/2) := by
    have := mul_le_mul_of_nonneg_left hs hq'.le
    rwa [mul_one_div_cancel hq'.ne'] at this
  by_contra hn
  have hn' := not_le.mp hn
  have := mul_lt_mul_of_pos_left hn' (mul_pos two_pos hs0)
  nlinarith

/-- High frequencies are seen by the mean square of the translations. -/
theorem average_ge (hq : 0 < q) {r : ℕ} (hr : 2 * q * r = len m) {k : ZMod (len m)}
    (hk : r ≤ height k) :
    (q : ℝ) ≤ ∑ h ∈ Finset.range q, (2 - 2 * cosine k ((h+1 : ℕ) : ZMod (len m))) := by
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · rw [mul_zero] at hr
      exact ((len_pos m).ne hr).elim
    · exact h
  have hl : 2 * q ≤ len m := by
    rw [← hr]
    exact Nat.le_mul_of_pos_right _ hr0
  have hlp : (0:ℝ) < len m := Nat.cast_pos.mpr (len_pos m)
  have hc (h : ℕ) (hh : h ∈ Finset.range q) :
      cosine k ((h+1 : ℕ) : ZMod (len m)) = Real.cos (freq m (height k) * (h+1)) := by
    have hh' := Finset.mem_range.mp hh
    rw [cosine_height,ZMod.val_cast_of_lt (by omega),Nat.cast_add_one]
  have hp := Real.pi_pos
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have h1 : Real.pi / q ≤ freq m (height k) := by
    unfold freq
    rw [div_le_div_iff₀ hq' hlp]
    have he : (len m : ℝ) = 2 * q * r := by exact_mod_cast hr.symm
    have hk' : (r:ℝ) ≤ height k := Nat.cast_le.mpr hk
    rw [he]
    have := mul_le_mul_of_nonneg_left hk' (mul_pos (mul_pos two_pos hp) hq').le
    linarith only [this]
  have h2 : freq m (height k) ≤ Real.pi := by
    have hh : (height k : ℝ) ≤ m + 1 := by exact_mod_cast height_le k
    have he : (len m : ℝ) = 2 * (m + 1) := by unfold len; push_cast; ring
    unfold freq
    rw [div_le_iff₀ hlp,he]
    have := mul_le_mul_of_nonneg_left hh (mul_pos two_pos hp).le
    linarith only [this]
  have h := sum_cos_le hq h1 h2
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_congr rfl hc,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  linarith only [h]

theorem normSq_wind_sub {L : ℕ} [NeZero L] (k x : ZMod L) :
    Complex.normSq (wind k x - 1) = 2 - 2 * cosine k x := by
  have h : Complex.normSq (wind k x) = 1 := by
    have h' : wind k x * (starRingEnd ℂ) (wind k x) = 1 := by
      rw [← wind_neg,← wind_add,add_neg_cancel,wind_comm,wind_zero]
    rw [Complex.mul_conj] at h'
    exact_mod_cast h'
  rw [Complex.normSq_sub,h,map_one,map_one,mul_one]
  change 1 + 1 - 2 * cosine k x = _
  ring

end Average

section Prism

variable {n M : ℕ} [NeZero n] [NeZero M]

theorem corr_last (x : Prism n M) :
    corr β (prismMap n M) i j (x.1,x.2.1,-x.2.2) = corr β (prismMap n M) i j x := by
  rw [corr_swap,corr_side,corr_swap]

theorem corr_form_nonneg (α : Prism n M → ℝ) :
    0 ≤ ∑ x, ∑ y, α x * α y * corr β (prismMap n M) i j (y-x) := by
  let G (η : Prism n M → Spin N) := ∑ x, α x * current (prismMap n M) i j x η
  have h : ∫ η, G η * G η ∂(PhaseDiagram.torusLaw N β (prismMap n M)).toMeasure =
      ∑ x, ∑ y, α x * α y * corr β (prismMap n M) i j (y-x) := by
    have hi (x y : Prism n M) : MeasureTheory.Integrable (fun η : Prism n M → Spin N =>
        (α x * α y) * (current (prismMap n M) i j x η * current (prismMap n M) i j y η))
        (PhaseDiagram.torusLaw N β (prismMap n M)).toMeasure :=
      (continuous_const.mul ((continuous_current _ i j x).mul
        (continuous_current _ i j y))).integrable_of_hasCompactSupport (.of_compactSpace _)
    have he (η : Prism n M → Spin N) : G η * G η = ∑ x, ∑ y, (α x * α y) *
        (current (prismMap n M) i j x η * current (prismMap n M) i j y η) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [he]
    rw [MeasureTheory.integral_finsetSum _ fun x _ =>
      MeasureTheory.integrable_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MeasureTheory.integral_const_mul,integral_current]
  rw [← h]
  exact MeasureTheory.integral_nonneg fun η => mul_self_nonneg _

theorem symbol_nonneg (h : ZMod n) (k l : ZMod M) : 0 ≤ symbol β i j n M h k l := by
  let f (b : Bool × Bool × Bool) (x : Prism n M) : ℝ :=
    (bif b.1 then cosine h x.1 else sine h x.1) *
      ((bif b.2.1 then cosine k x.2.1 else sine k x.2.1) *
        (bif b.2.2 then cosine l x.2.2 else sine l x.2.2))
  have hf (x y : Prism n M) : ∑ b, f b x * f b y =
      cosine h (y-x).1 * (cosine k (y-x).2.1 * cosine l (y-x).2.2) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,f,Bool.cond_true,Bool.cond_false,
      Prod.fst_sub,Prod.snd_sub,cosine_sub]
    ring
  have hs : ∑ b, ∑ x, ∑ y, f b x * f b y * corr β (prismMap n M) i j (y-x) =
      Fintype.card (Prism n M) * symbol β i j n M h k l := by
    rw [symbol,← sum_difference]
    calc
      _ = ∑ x, ∑ y, ∑ b, f b x * f b y * corr β (prismMap n M) i j (y-x) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul,hf,mul_comm]
  have hp : 0 ≤ ∑ b, ∑ x, ∑ y, f b x * f b y * corr β (prismMap n M) i j (y-x) :=
    Finset.sum_nonneg fun b _ => corr_form_nonneg (f b)
  rw [hs] at hp
  exact nonneg_of_mul_nonneg_right hp (Nat.cast_pos.mpr Fintype.card_pos)

/-- The mean square of the transverse differences up to `q` steps. -/
def roughness (q : ℕ) (α : Prism n M → ℝ) : ℝ :=
  ∑ h ∈ Finset.range q, (∑ x, (α (x + (0,((h+1 : ℕ) : ZMod M),0)) - α x)^2 +
    ∑ x, (α (x + (0,0,((h+1 : ℕ) : ZMod M))) - α x)^2)

theorem roughness_eq (q : ℕ) (α : Prism n M → ℝ) :
    (n * M^2 : ℕ) * roughness q α = ∑ k, (∑ h ∈ Finset.range q,
      ((2 - 2 * cosine k.2.1 ((h+1 : ℕ) : ZMod M)) +
        (2 - 2 * cosine k.2.2 ((h+1 : ℕ) : ZMod M)))) * power α k := by
  have h1 (h : ZMod M) (k : Prism n M) : character k (0,h,0) = wind k.2.1 h := by
    simp only [character,wind_comm _ 0,wind_zero,one_mul,mul_one]
  have h2 (h : ZMod M) (k : Prism n M) : character k (0,0,h) = wind k.2.2 h := by
    simp only [character,wind_comm _ 0,wind_zero,one_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,roughness,Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_add,← sum_power,← sum_power,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [power_difference,power_difference,h1,h2,normSq_wind_sub,normSq_wind_sub]
  ring

end Prism

/-- The variance is at least its value at the corner frequency, up to the
transverse differences. -/
theorem form_ge {r m q s : ℕ} (hβ : 0 ≤ β) (hq : 0 < q) (hs : 2 * q * s = len m)
    {κ : ZMod (len m)} (hk : height κ = s) (hm : s ≤ m)
    (α : Prism (len r) (len m) → ℝ) :
    symbol β i j (len r) (len m) 0 κ κ * (∑ x, α x^2 - roughness q α / q) ≤
      ∑ x, ∑ y, α x * α y * corr β (prismMap (len r) (len m)) i j (y-x) := by
  let Λ := symbol β i j (len r) (len m) 0 κ κ
  have hΛ : 0 ≤ Λ := symbol_nonneg _ _ _
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  let w (k : Prism (len r) (len m)) : ℝ := ∑ h ∈ Finset.range q,
    ((2 - 2 * cosine k.2.1 ((h+1 : ℕ) : ZMod (len m))) +
      (2 - 2 * cosine k.2.2 ((h+1 : ℕ) : ZMod (len m))))
  have hn (k x : ZMod (len m)) : 0 ≤ 2 - 2 * cosine k x := by
    rw [← normSq_wind_sub]
    exact Complex.normSq_nonneg _
  have hp (k : Prism (len r) (len m)) :
      Λ * (1 - w k / q) ≤ cosineSymbol (corr β (prismMap (len r) (len m)) i j) k := by
    have hw : w k = ∑ h ∈ Finset.range q, (2 - 2 * cosine k.2.1 ((h+1 : ℕ) : ZMod (len m))) +
        ∑ h ∈ Finset.range q, (2 - 2 * cosine k.2.2 ((h+1 : ℕ) : ZMod (len m))) :=
      Finset.sum_add_distrib
    have h1 : 0 ≤ ∑ h ∈ Finset.range q, (2 - 2 * cosine k.2.1 ((h+1 : ℕ) : ZMod (len m))) :=
      Finset.sum_nonneg fun _ _ => hn _ _
    have h2 : 0 ≤ ∑ h ∈ Finset.range q, (2 - 2 * cosine k.2.2 ((h+1 : ℕ) : ZMod (len m))) :=
      Finset.sum_nonneg fun _ _ => hn _ _
    change _ ≤ symbol β i j (len r) (len m) k.1 k.2.1 k.2.2
    by_cases hlow : height k.2.1 ≤ s ∧ height k.2.2 ≤ s
    · have hc := symbol_ge (β := β) (i := i) (j := j) hβ k.1 (hk ▸ hlow.1) (hk ▸ hlow.2)
        (hk.trans_le hm)
      refine le_trans ?_ hc
      have : 0 ≤ w k / q := div_nonneg (by rw [hw]; exact add_nonneg h1 h2) hq'.le
      nlinarith
    · have hh : (q:ℝ) ≤ w k := by
        rw [hw]
        rcases not_and_or.mp hlow with h | h
        · linarith only [average_ge hq hs (not_le.mp h).le,h2]
        · linarith only [average_ge hq hs (not_le.mp h).le,h1]
      have : 1 ≤ w k / q := (one_le_div hq').mpr hh
      refine le_trans ?_ (symbol_nonneg _ _ _)
      nlinarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (hp k) (power_nonneg α k)
  rw [sum_symbol_power (fun x => corr_time x.1 x.2) (fun x => corr_side x.1 x.2.1 x.2.2)
    corr_last α] at hsum
  have hl : ∑ k, Λ * (1 - w k / q) * power α k =
      (len r * (len m)^2 : ℕ) * (Λ * (∑ x, α x^2 - roughness q α / q)) := by
    have h1 := sum_power α
    have h2 := roughness_eq q α
    have h3 : ∑ k, Λ * (1 - w k / q) * power α k =
        Λ * ∑ k, power α k - Λ / q * ∑ k, w k * power α k := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h3,h1,← h2]
    ring
  rw [hl] at hsum
  have hc : (0:ℝ) < (len r * (len m)^2 : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (len_pos r) (pow_pos (len_pos m) 2))
  exact le_of_mul_le_mul_left hsum hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
