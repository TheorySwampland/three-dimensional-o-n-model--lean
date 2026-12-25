module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Point

/-! The sum of the squares of a joint cumulant over positions of one diameter in a cube of the
same size, corollary 1 of research/phase-diagram/work/deficit-merge.md. A layer for the first
coordinates gives a power for every label, an interval for one label gives a small power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset MeasureTheory
open Table.Layer Table.Position Table.Rank Model

/-- An interval for the first coordinate of one label bounds the rank integral from below. -/
theorem band_energy {ι : Type} [Fintype ι] {y : ι × Fin 3 → ℤ} {mask : Fin 2 → ι → Prop}
    {τ : Fin 2 → ℝ} {a : ι} (ha : mask 1 a) {Λ L κ : ℝ} (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) (hκ : 0 ≤ κ)
    (h1 : τ 1 < y (a, 0)) (h2 : (y (a, 0) : ℝ) ≤ τ 1 + Λ) :
    Real.exp (-(κ * energy (rows mask) (offset mask τ) L y)) ≤ min 1 (Λ / L) ^ κ := by
  classical
  have hr0 (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) :
      0 ≤ ∫ w in u..v, (rankAt (rows mask) (offset mask τ) y w : ℝ) / w :=
    intervalIntegral.integral_nonneg huv fun w hw =>
      div_nonneg (Nat.cast_nonneg _) (by linarith [hw.1])
  have hE0 : 0 ≤ energy (rows mask) (offset mask τ) L y := hr0 1 L le_rfl hL
  rcases le_total L Λ with h | h
  · rw [min_eq_left ((one_le_div (by linarith)).2 h), Real.one_rpow, Real.exp_le_one_iff]
    have := mul_nonneg hκ hE0
    linarith
  have hL0 : 0 < L := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hE : Real.log (L / Λ) ≤ energy (rows mask) (offset mask τ) L y := by
    have hi (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) := rankAt_integrable (rows mask) (offset mask τ) y hu huv
    rw [energy, ← intervalIntegral.integral_add_adjacent_intervals (hi 1 Λ le_rfl hΛ) (hi Λ L hΛ h),
      ← integral_inv_of_pos hΛ0 hL0]
    refine le_add_of_nonneg_of_le (hr0 1 Λ le_rfl hΛ) ?_
    refine intervalIntegral.integral_mono_on h ?_ (hi Λ L hΛ h) fun w hw => ?_
    · refine (continuousOn_inv₀.mono fun w hw => ?_).intervalIntegrable
      rw [Set.uIcc_of_le h] at hw
      exact (hΛ0.trans_le hw.1).ne'
    have hw0 : 0 < w := hΛ0.trans_le hw.1
    rw [inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hw0.le
    have h3 : 0 < rankAt (rows mask) (offset mask τ) y w := by
      rw [rankAt]
      refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨linear (rows mask) (.inr (1, a)),
        Submodule.subset_span ⟨_, ?_, rfl⟩⟩, fun e => ?_⟩
      · change |Table.Position.value _ _ _ _| ≤ w
        rw [value_first ha]
        exact abs_le.2 ⟨by linarith, by linarith [hw.1]⟩
      · have h4 := congrFun (congrArg Subtype.val e) (a, 0)
        simp [linear, rows, ha] at h4
    exact_mod_cast h3
  rw [min_eq_right ((div_le_one hL0).2 h), Real.rpow_def_of_pos (by positivity)]
  refine Real.exp_le_exp.2 ?_
  have h3 : Real.log (Λ / L) = -Real.log (L / Λ) := by rw [← Real.log_inv, inv_div]
  rw [h3]
  have := mul_le_mul_of_nonneg_left hE hκ
  linarith

theorem position_injective {ι : Type} : Function.Injective (position : (ι → Site) → ι × Fin 3 → ℤ) :=
  fun _ _ h => funext fun i => funext fun c => congrFun h (i, c)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- Corollary 1. -/
theorem class_sum (h : Setting β ν i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ (n₀ : ℕ) (C : ℝ), 1 ≤ n₀ ∧ 1 ≤ C ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ L : ℝ, 1 ≤ L → L ≤ R → ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
        Fintype.card ι ≤ n → ∀ (T : Finset ι) (a : ι) (τ : Fin 2 → ℝ) (Λ Λ' : ℝ), 1 ≤ Λ → 1 ≤ Λ' →
          ∀ (o : Site) (X : Finset (ι → Site)), (∀ x ∈ X, ∀ k c, |(x k c : ℝ) - o c| ≤ 4 * L) →
            (∀ x ∈ X, ∀ k ∉ T, τ 0 < x k 0 ∧ (x k 0 : ℝ) ≤ τ 0 + Λ) →
              (∀ x ∈ X, τ 1 < x a 0 ∧ (x a 0 : ℝ) ≤ τ 1 + Λ') →
                ((n:ℝ) ^ 20 ≤ L → ∀ x ∈ X, ∃ k l c, L < |(x k c : ℝ) - x l c|) →
                  ∑ x ∈ X, kernel i j ν x ^ 2 ≤ (C * n) ^ (3006 * Fintype.card ι) *
                    (double i j ν R * (R / L) ^ ρ) ^ (2 * Fintype.card ι) *
                      (min 1 (Λ / L) ^ thin ι T * min 1 (Λ' / L) ^ (1 / 20000 : ℝ)) *
                        L ^ (3 * Fintype.card ι) := by
  classical
  obtain ⟨n₀, hn₀, hpt⟩ := kernel_point h hρ0 hρ C₀
  obtain ⟨C, hC, hps⟩ := position_sum (α := 1 - 1/20000) (K := 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨n₀, 12 * C, hn₀, by linarith, ?_⟩
  intro n hn R hR hrec L hL hLR ι _ _ h2 hdn T a τ Λ Λ' hΛ hΛ' o X hbox hlay hband hwide
  set d := Fintype.card ι with hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn₀.trans hn
  have hL0 : 0 < L := by linarith
  let mask (m : Fin 2) (k : ι) : Prop := if m = 0 then k ∉ T else k = a
  have hb : 0 < double i j ν R := (Growth.profile h.state h.ne).double_pos R
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  set P := (n:ℝ) ^ (3000 * d) * (double i j ν R * (R / L) ^ ρ) ^ (2 * d) * min 1 (Λ / L) ^ thin ι T
  have hP : 0 ≤ P := by positivity
  set E := fun y => energy (rows mask) (offset mask τ) L y
  have h1 (x) (hx : x ∈ X) : kernel i j ν x ^ 2 ≤
      P * min 1 (Λ' / L) ^ (1/20000 : ℝ) * Real.exp ((1 - 1/20000) * E (position x)) := by
    have h3 := hpt n hn R hR hrec L hL hLR ι h2 hdn x mask τ T Λ hΛ (fun k hk => by simpa [mask] using hk)
      (hlay x hx) fun h => hwide h x hx
    have h4 := band_energy (y := position x) (mask := mask) (τ := τ) (a := a) (by simp [mask]) hΛ' hL
      (κ := 1/20000) (by norm_num) (hband x hx).1 (hband x hx).2
    refine h3.trans ?_
    have e : Real.exp ((1 - 1/10^4) * E (position x)) =
        Real.exp (-(1/20000 * E (position x))) * Real.exp ((1 - 1/20000) * E (position x)) := by
      rw [← Real.exp_add]; congr 1; ring
    change P * Real.exp ((1 - 1/10^4) * E (position x)) ≤ _
    rw [e, mul_assoc P]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le) hP
  have h5 : ∑ x ∈ X, Real.exp ((1 - 1/20000) * E (position x)) ≤
      (C * (1 + Fintype.card (Index ι))) ^ (3 * d) * L ^ (3 * d) := by
    rw [← sum_image (s := X) (g := position) (f := fun y => Real.exp ((1 - 1/20000) * E y))
      fun x _ x' _ h => position_injective h]
    have h6 := hps (ι × Fin 3) (Index ι) (rows mask) (offset mask τ) (fun p => o p.2) L hL
      (X.image position) fun y hy p => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact hbox x hx p.1 p.2
    rwa [Fintype.card_prod, Fintype.card_fin, mul_comm _ 3] at h6
  have h7 : C * (1 + Fintype.card (Index ι)) ≤ (12 * C * n) ^ 2 := by
    have e : (Fintype.card (Index ι) : ℝ) = 9 * d ^ 2 + 2 * d := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      push_cast; ring
    have hd' : (d:ℝ) ≤ n := by exact_mod_cast hdn
    have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
    rw [e]
    have h8 : 1 + (9 * (d:ℝ) ^ 2 + 2 * d) ≤ 12 * n ^ 2 := by nlinarith
    calc C * (1 + (9 * (d:ℝ) ^ 2 + 2 * d)) ≤ C * (12 * n ^ 2) := by gcongr
      _ ≤ (C * C) * (144 * n ^ 2) := by nlinarith [sq_nonneg (n:ℝ), mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ C * (n:ℝ) ^ 2)]
      _ = _ := by ring
  have h9 : (1:ℝ) ≤ 12 * C := by linarith
  have h10 : (n:ℝ) ≤ 12 * C * n := le_mul_of_one_le_left (by linarith) h9
  have hw : 0 ≤ min 1 (Λ' / L) ^ (1/20000 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hw' : 0 ≤ min 1 (Λ / L) ^ thin ι T := Real.rpow_nonneg (by positivity) _
  have hPP : P ≤ (12 * C * n) ^ (3000 * d) * (double i j ν R * (R / L) ^ ρ) ^ (2 * d) *
      min 1 (Λ / L) ^ thin ι T := by
    change (n:ℝ) ^ (3000 * d) * _ * _ ≤ _
    gcongr
  calc _ ≤ ∑ x ∈ X, P * min 1 (Λ' / L) ^ (1/20000 : ℝ) * Real.exp ((1 - 1/20000) * E (position x)) :=
        sum_le_sum h1
    _ ≤ P * min 1 (Λ' / L) ^ (1/20000 : ℝ) *
          (((12 * C * n) ^ 2) ^ (3 * d) * L ^ (3 * d)) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) (mul_nonneg hP hw)
        gcongr
    _ ≤ (12 * C * n) ^ (3000 * d) * (double i j ν R * (R / L) ^ ρ) ^ (2 * d) *
          min 1 (Λ / L) ^ thin ι T * min 1 (Λ' / L) ^ (1/20000 : ℝ) *
            (((12 * C * n) ^ 2) ^ (3 * d) * L ^ (3 * d)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPP hw) (by positivity)
    _ = _ := by
        rw [← pow_mul, show 3006 * d = 3000 * d + 2 * (3 * d) by ring, pow_add]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
