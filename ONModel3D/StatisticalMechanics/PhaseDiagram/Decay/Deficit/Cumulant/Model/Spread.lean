module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Decay
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Mean

/-! The sums of the covariances of the amplitudes over a cube at a record, (P4) and the sum over
the shells in lemma 1 of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

theorem mem_cube {s : ℕ} {z : Site} : z ∈ Table.Smooth.box s ↔ radius z ≤ s := by
  rw [mem_box, Growth.radius_le_iff]
  exact forall_congr' fun c => by rw [Int.abs_eq_natAbs]; omega

theorem card_cube (s : ℕ) : #(Table.Smooth.box s) = (2 * s + 1) ^ 3 := by
  rw [Table.Smooth.box, Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_fin]
  congr 1; omega

/-- The sum of a radial function over a cube. -/
theorem sum_cube {f : ℕ → ℝ} (hf : ∀ u, 0 ≤ f u) (s : ℕ) : ∑ z ∈ Table.Smooth.box s, f (radius z) ≤
    26 * ∑ u ∈ range (s + 1), (1 + (u:ℝ)) ^ 2 * f u := by
  induction s with
  | zero =>
    have hb : Table.Smooth.box 0 = {(0 : Site)} := by
      ext z; rw [mem_cube, mem_singleton, Nat.le_zero, Growth.radius_eq_zero]
    rw [hb, sum_singleton, Growth.radius_zero, zero_add, sum_range_one]
    have := hf 0
    simp only [Nat.cast_zero, add_zero, one_pow, one_mul]
    linarith
  | succ s ih =>
    have hsub : Table.Smooth.box s ⊆ Table.Smooth.box (s + 1) := fun z hz =>
      mem_cube.2 ((mem_cube.1 hz).trans (Nat.le_succ s))
    rw [← sum_sdiff hsub, sum_range_succ, mul_add, add_comm]
    refine add_le_add ih ?_
    have h1 : ∑ z ∈ Table.Smooth.box (s + 1) \ Table.Smooth.box s, f (radius z) =
        (#(Table.Smooth.box (s + 1) \ Table.Smooth.box s) : ℝ) * f (s + 1) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun z hz => ?_
      have h2 := mem_sdiff.1 hz
      rw [mem_cube, mem_cube] at h2
      rw [show radius z = s + 1 by omega]
    have h3 : (#(Table.Smooth.box (s + 1) \ Table.Smooth.box s) : ℝ) ≤
        26 * (1 + ((s + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [card_sdiff_of_subset hsub, card_cube, card_cube]
      have hn : (2 * (s + 1) + 1) ^ 3 ≤ 26 * (1 + (s + 1)) ^ 2 + (2 * s + 1) ^ 3 :=
        Nat.le.intro (k := 2 * s ^ 2 + 56 * s + 78) (by ring)
      exact_mod_cast Nat.sub_le_iff_le_add.mpr hn
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (hf _)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- At a record the covariances spread over a cube of the radius `s` as a constant of the size of
the amplitude at the scale `s`. -/
theorem spread_record (h : Setting β ν i j) {ρ : ℝ} (hρ' : 2 * ρ ≤ 5 / 2) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, IsRecord (double i j ν) ρ C₀ R → ∀ s : ℕ, 1 ≤ s → s ≤ R →
      Spread i j ν C s (double i j ν R * ((R:ℝ) / s) ^ ρ) ∧
        ∀ x, link ν.toMeasure (amp i j x) (amp i j x) ≤ C * (double i j ν R * (R:ℝ) ^ ρ) ^ 2 := by
  obtain ⟨C, hC, hr⟩ := Source.amp_link_record h (ρ := ρ) C₀
  refine ⟨261 * C, by positivity, fun R hrec s hs hsR => ⟨⟨Source.amp_link_nonneg h, fun x y => ?_⟩,
    fun x => ?_⟩⟩
  · have hs0 : (0:ℝ) < s := by exact_mod_cast hs
    have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
    have hR0 : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    set b := double i j ν R * ((R:ℝ) / s) ^ ρ with hb
    set u := y - x
    let f (l : ℕ) : ℝ := C * (((R:ℝ) / (max 1 (min l s) : ℕ)) ^ ρ * double i j ν R) ^ 2
    have hf (l : ℕ) : 0 ≤ f l := by positivity
    have hfl (l : ℕ) (hl : 1 ≤ l) (hls : l ≤ s) : f l ≤ C * b ^ 2 * (((s:ℝ) / l) ^ 2 * √((s:ℝ) / l)) := by
      have hl0 : (0:ℝ) < l := by exact_mod_cast hl
      have h1 : 1 ≤ (s:ℝ) / l := (one_le_div hl0).2 (by exact_mod_cast hls)
      have h2 := Source.power_le (ρ := ρ) hρ' h1
      have e : max 1 (min l s) = l := by omega
      have e2 : (R:ℝ) / l = R / s * (s / l) := by field_simp
      calc f l = C * b ^ 2 * ((s:ℝ) / l) ^ (2 * ρ) := by
            simp only [f, e]
            rw [e2, Real.mul_rpow (by positivity) (by positivity), hb, mul_comm 2 ρ,
              Real.rpow_mul (by positivity), Real.rpow_two]
            ring
        _ ≤ _ := by gcongr
    have key (z : Site) : link ν.toMeasure (amp i j x) (amp i j (y + z)) ≤ f (radius (u + z)) := by
      refine hr R hrec (max 1 (min (radius (u + z)) s)) (le_max_left _ _)
        (max_le (hs.trans hsR) ((min_le_right _ _).trans hsR)) x (y + z) ?_
      rw [show y + z - x = u + z by simp only [u]; abel]
      exact max_le_max le_rfl (min_le_left _ _)
    have hfs : f s ≤ C * b ^ 2 := by
      refine (hfl s hs le_rfl).trans_eq ?_
      rw [div_self hs0.ne', Real.sqrt_one]; ring
    have hin : ∑ z ∈ Table.Smooth.box s, f (radius z) ≤ 26 * (9 * (C * b ^ 2) * s ^ 3) := by
      refine (sum_cube hf s).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine Source.shell_sum (by positivity) ?_ hfl
      have h0 : f 0 = f 1 := by
        have e0 : max 1 (min 0 s) = max 1 (min 1 s) := by omega
        simp only [f, e0]
      have h1 := hfl 1 le_rfl hs
      rw [Nat.cast_one, div_one] at h1
      have h2 : (s:ℝ) ^ 2 * √s ≤ s ^ 3 := by
        have : √(s:ℝ) ≤ s := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        nlinarith [sq_nonneg (s:ℝ)]
      rw [h0]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    let S := Table.Smooth.box s
    have hsplit : ∑ z ∈ S, f (radius (u + z)) ≤ ∑ z ∈ S, f (radius z) + ∑ z ∈ S, C * b ^ 2 := by
      rw [← sum_filter_add_sum_filter_not S fun z => radius (u + z) ≤ s]
      refine add_le_add ?_ ?_
      · refine (sum_map (S.filter fun z => radius (u + z) ≤ s) (addLeftEmbedding u)
          fun v => f (radius v)).symm.trans_le ?_
        refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hf _
        obtain ⟨z, hz, rfl⟩ := mem_map.1 hv
        exact mem_cube.2 (mem_filter.1 hz).2
      · refine (sum_le_sum fun z hz => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ S) fun z _ _ => by positivity)
        have h1 : f (radius (u + z)) = f s := by
          have := (mem_filter.1 hz).2
          simp only [f]
          rw [show min (radius (u + z)) s = min s s by omega]
        exact h1.trans_le hfs
    have hcard : (#S : ℝ) ≤ 27 * s ^ 3 := by
      rw [card_cube]
      push_cast
      calc (2 * (s:ℝ) + 1) ^ 3 ≤ (3 * s) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    refine (sum_le_sum fun z _ => key z).trans (hsplit.trans ?_)
    rw [sum_const, nsmul_eq_mul]
    calc _ ≤ 26 * (9 * (C * b ^ 2) * s ^ 3) + 27 * s ^ 3 * (C * b ^ 2) := by gcongr
      _ = _ := by ring
  · have h1 := hr R hrec 1 le_rfl (by omega) x x (by simp)
    rw [Nat.cast_one, div_one] at h1
    refine h1.trans ?_
    have h2 : 0 ≤ C * ((R:ℝ) ^ ρ * double i j ν R) ^ 2 := by positivity
    calc _ ≤ 261 * (C * ((R:ℝ) ^ ρ * double i j ν R) ^ 2) := by linarith
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end
