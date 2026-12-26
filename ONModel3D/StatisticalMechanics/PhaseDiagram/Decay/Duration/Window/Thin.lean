module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Close
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Plane

/-! Uniform absolute continuity on the lattice of the square of the short-distance loss.
It costs at most a constant times the square root of the relative radius in a small ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter Finset
open Decay.Far (loss loss_nonneg loss_square_sum)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

theorem loss_local : ∃ C : ℝ, 0 < C ∧ ∀ X T : ℕ, 1 ≤ X → 1 ≤ T →
    ∑ v ∈ box T, loss X (max 1 (radius v)) ^ 2 ≤ C * X ^ 2 * √(X * (T : ℝ)) := by
  obtain ⟨C, hc, hC⟩ := loss_square_sum
  refine ⟨C, hc, fun X T hX hT => ?_⟩
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hq : 0 < (X : ℝ) / T := by positivity
  have he : (((X : ℝ) / T) ^ (5 / 4 : ℝ)) ^ 2 = ((X : ℝ) / T) ^ 2 * √((X : ℝ) / T) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, Real.sqrt_eq_rpow, ← Real.rpow_two,
      ← Real.rpow_add hq]
    norm_num
  have he' : √(X * (T : ℝ)) = √((X : ℝ) / T) * T := by
    rw [show X * (T : ℝ) = (X : ℝ) / T * T ^ 2 by field_simp, Real.sqrt_mul hq.le,
      Real.sqrt_sq hT'.le]
  calc
    _ = (((X : ℝ) / T) ^ (5 / 4 : ℝ)) ^ 2 *
        ∑ v ∈ box T, loss T (max 1 (radius v)) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by rw [Chain.loss_rescale hT, mul_pow]
    _ ≤ (((X : ℝ) / T) ^ (5 / 4 : ℝ)) ^ 2 * (C * T ^ 3) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hC T hT)) (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (Ratio.box_mono (by omega)) (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [he, he']; field_simp

theorem loss_tail (L : ℕ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℕ in atTop, ∀ B : Finset Site,
      ∑ v ∈ B, loss (L * R) (max 1 (radius v)) ^ 2 ≤
        ε * (R : ℝ) ^ 3 + B.card * M := by
  obtain ⟨C, hc, hC⟩ := loss_local
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let a := ε / (C * L ^ 2)
  let ρ := a ^ 2 / (2 * L)
  let M := ((4 * (L : ℝ) / ρ) ^ (5 / 4 : ℝ)) ^ 2
  have ha : 0 < a := by unfold a; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (1 / ρ)
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1] with R hR₀' hR B
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : 1 ≤ ρ * R := (div_le_iff₀' hρ).mp (hR₀.trans (by exact_mod_cast hR₀'))
  let T := ⌈ρ * R⌉₊
  have hT : ρ * R ≤ T := Nat.le_ceil _
  have hT1 : 1 ≤ T := by exact_mod_cast h1.trans hT
  have hT2 : (T : ℝ) ≤ 2 * ρ * R := by
    have h2 : (T : ℝ) < ρ * R + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h2 : √(((L * R : ℕ) : ℝ) * T) ≤ a * R := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    refine (mul_le_mul_of_nonneg_left hT2 (by positivity)).trans_eq ?_
    unfold ρ
    field_simp
  let g (z : Site) := loss (L * R) (max 1 (radius z)) ^ 2
  have h3 : ∑ v ∈ box T, g v ≤ ε * (R : ℝ) ^ 3 := by
    refine (hC _ T (Nat.mul_pos hL hR) hT1).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    unfold a
    push_cast
    field_simp
  have h4 (z : Site) (hz : z ∉ box T) : g z ≤ M := by
    have h5 : T < radius z := lt_of_not_ge (fun h => hz (radius_le.mp h))
    have hd : ρ * R ≤ ((max 1 (radius z) : ℕ) : ℝ) :=
      hT.trans (by exact_mod_cast h5.le.trans (le_max_right _ _))
    refine pow_le_pow_left₀ (loss_nonneg _ _) (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) 2
    refine (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 * ((L * R : ℕ) : ℝ))
      (by positivity) hd).trans_eq ?_
    push_cast
    field_simp
  change ∑ v ∈ B, g v ≤ _
  rw [← sum_inter_add_sum_sdiff B (box T) g]
  refine add_le_add ((sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun _ _ _ => sq_nonneg _)).trans h3)
    ((sum_le_card_nsmul _ _ M fun z hz => h4 z (mem_sdiff.mp hz).2).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hM.le

/-- A set containing a small fraction of the sites has small mass uniformly in the centre. -/
theorem loss_small (L : ℕ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ R : ℕ in atTop, ∀ B : Finset Site, (B.card : ℝ) ≤ η * R ^ 3 →
      ∀ x : Site, ∑ y ∈ B, Chain.siteLoss (L * R) x y ^ 2 ≤ ε * (R : ℝ) ^ 3 := by
  obtain ⟨M, hm, hM⟩ := loss_tail L hL (half_pos hε)
  refine ⟨ε / (2 * M), by positivity, ?_⟩
  filter_upwards [hM] with R hR B hB x
  let e : Site ↪ Site := (Equiv.subLeft x).toEmbedding
  have h1 := hR (B.map e)
  rw [card_map, sum_map] at h1
  refine h1.trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB hm.le)).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
