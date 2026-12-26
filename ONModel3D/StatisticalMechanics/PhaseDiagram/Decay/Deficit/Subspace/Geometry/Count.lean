module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Basis

/-! Size of a layer, its number of directions, and the total rank of the coarse field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Filter

variable {A ε b : ℝ} {R r k w g W : ℕ} {p : ℤ} {M : Mesh A R r p ε}

theorem real_pow_three (x : ℝ) : x^(3:ℝ) = x^3 :=
  by exact_mod_cast Real.rpow_natCast x 3

theorem front_card (p : ℤ) (w R : ℕ) :
    #(front₀ p 0 w R) = (w+1) * ((4*R+1)^2) := by
  rw [front₀, Pi.card_Icc, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Int.card_Icc]
  have h₁ : (p + (w:ℤ) + 1 - (p + (0:ℕ))).toNat = w + 1 := by omega
  have h₂ : ((2*(R:ℤ)) + 1 - -(2*(R:ℤ))).toNat = 4*R+1 := by omega
  rw [h₁, h₂]
  change (w+1)*(4*R+1)*((2*(R:ℤ) + 1 - -(2*(R:ℤ))).toNat) = _
  rw [h₂]
  ring

theorem front_card_le (p : ℤ) (hw : 1 ≤ w) (hR : 1 ≤ R) :
    (#(front₀ p 0 (2*w) R) : ℝ) ≤ 75 * w * (R:ℝ)^2 := by
  rw [front_card]
  push_cast
  have hw₁ := cast_one hw
  have hR₁ := cast_one hR
  calc (2 * (w:ℝ) + 1) * (4 * R + 1 : ℝ)^2 ≤ (3 * w) * (5 * (R:ℝ))^2 := by gcongr <;> linarith
    _ = _ := by ring

theorem front_cube (p : ℤ) (hR : 1 ≤ R) :
    (#(front₀ p 0 R R) : ℝ) ≤ 75 * (R:ℝ)^3 := by
  have hs : front₀ p 0 R R ⊆ front₀ p 0 (2*R) R := fun x hx => by
    rw [mem_front₀] at hx ⊢
    omega
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((front_card_le p hR hR).trans_eq (by ring))

theorem Scales.r_pos (h : Scales A R r g W) : 1 ≤ r := by have := h.order; omega

theorem Scales.g_le (h : Scales A R r g W) : g ≤ R := h.le.trans (by have := h.small; omega)

theorem Scales.W_pos (h : Scales A R r g W) : 1 ≤ W := h.first.trans h.le

theorem Scales.W_le (h : Scales A R r g W) : W ≤ R := by have := h.small; omega

namespace Mesh

variable (M : Mesh A R r p ε)

theorem height_pos (i : M.Part) : 1 ≤ M.height i := M.scales.first.trans (M.heights i).1

theorem height_le (i : M.Part) : M.height i ≤ R := (M.heights i).2.trans M.scales.W_le

theorem sites_count (i : M.Part) :
    (#(M.sites i):ℝ) ≤ 75 * M.height i * (R:ℝ)^2 :=
  (Nat.cast_le.mpr (card_le_card (M.thin i))).trans
    (front_card_le p (M.height_pos i) M.scales.radius)

theorem ratio_ge (i : M.Part) : (r:ℝ)^(A-3) ≤ (R:ℝ)/M.height i :=
  M.scales.ratio_ge.trans (div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr (M.height_pos i)) (Nat.cast_le.mpr (M.heights i).2))

theorem ratio_le (i : M.Part) : (R:ℝ)/M.height i ≤ (r:ℝ)^(A+2) :=
  (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr M.scales.first)
    (Nat.cast_le.mpr (M.heights i).1)).trans M.scales.ratio_le

theorem edge_ratio (i : M.Part) :
    (M.height i:ℝ) / M.edge i ≤ 2 * ((R:ℝ)/M.height i)^ε := by
  have hp : (0:ℝ) < R := Nat.cast_pos.mpr M.scales.radius
  have hw : (0:ℝ) < M.height i := Nat.cast_pos.mpr (M.height_pos i)
  have he : (0:ℝ) < M.edge i := Nat.cast_pos.mpr (M.edges i).1
  have h := M.ideal_upper i
  rw [ideal, Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ he, mul_right_comm]
  exact h

theorem dimensions (i : M.Part) :
    (M.height i:ℝ) * (R:ℝ)^2 / (M.edge i:ℝ)^3 ≤
      8 * ((R:ℝ)/M.height i)^(2+3*ε) := by
  have hp : (0:ℝ) < R := Nat.cast_pos.mpr M.scales.radius
  have hw : (0:ℝ) < M.height i := Nat.cast_pos.mpr (M.height_pos i)
  have he : (0:ℝ) < M.edge i := Nat.cast_pos.mpr (M.edges i).1
  calc
    _ = ((R:ℝ)/M.height i)^2 * ((M.height i:ℝ)/M.edge i)^3 := by field_simp
    _ ≤ ((R:ℝ)/M.height i)^2 * (2 * ((R:ℝ)/M.height i)^ε)^3 := by
      gcongr
      exact M.edge_ratio i
    _ = _ := by
      rw [Real.rpow_add (by positivity), mul_comm 3 ε, Real.rpow_two, Real.rpow_mul (by positivity),
        real_pow_three]
      ring

end Mesh

namespace Basis

variable (P : Basis M k b)

theorem coarse_count (i : M.Part) : (P.n i:ℝ) ≤
    75 * b * ((M.height i:ℝ)/R) * ((M.edge i:ℝ)/R)^(-(3:ℝ)) := by
  have hp : (0:ℝ) < R := Nat.cast_pos.mpr M.scales.radius
  have he : (0:ℝ) < M.edge i := Nat.cast_pos.mpr (M.edges i).1
  have hb := zero_le_one.trans P.bound
  refine (P.frame i).count.trans
    ((mul_le_mul_of_nonneg_left (M.sites_count i) (by positivity)).trans_eq ?_)
  rw [Real.rpow_neg (by positivity), real_pow_three]
  field_simp

theorem rank_layer (i : M.Part) :
    (P.n i : ℝ) ≤ 600 * b * (r:ℝ)^((A+2)*(2+3*ε)) := by
  have hb := zero_le_one.trans P.bound
  have he := M.positive
  refine (P.frame i).count.trans
    ((mul_le_mul_of_nonneg_left (M.sites_count i) (by positivity)).trans ?_)
  calc _ = 75 * b * ((M.height i:ℝ) * (R:ℝ)^2 / (M.edge i:ℝ)^3) := by ring
    _ ≤ 75 * b * (8 * ((R:ℝ)/M.height i)^(2+3*ε)) :=
      mul_le_mul_of_nonneg_left (M.dimensions i) (by positivity)
    _ ≤ 75 * b * (8 * ((r:ℝ)^(A+2))^(2+3*ε)) := by
      gcongr
      exact M.ratio_le i
    _ = _ := by rw [← Real.rpow_mul (Nat.cast_nonneg _ )]; ring

theorem rank (hb : 1 ≤ b) :
    ∀ᶠ r : ℕ in atTop, ∀ {A ε : ℝ} {R k : ℕ} {p : ℤ} {M : Mesh A R r p ε}
      (P : Basis M k b), (A+2)*ε ≤ 1/3 → (Fintype.card P.Index:ℝ) ≤ (r:ℝ)^(2*A+6) := by
  filter_upwards [exp_log (6 / Real.log 2 * (600*b)) (show (0:ℝ) < 1 by norm_num)] with
    r h A ε R k p M P he
  have hb₀ := zero_le_one.trans hb
  simp only [Index, Fintype.card_sigma, Nat.cast_sum, Fintype.card_fin]
  refine (sum_le_card_nsmul _ _ _ fun i _ => P.rank_layer i).trans ?_
  rw [nsmul_eq_mul, card_univ, Fintype.card_option, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one, ← mul_assoc]
  refine exp_mul M.scales.r_pos ?_ (le_refl _) (by positivity) (by linarith) (a := 1)
  exact (mul_le_mul_of_nonneg_right M.number (by positivity : 0 ≤ 600*b)).trans
    ((mul_right_comm _ _ _).le.trans h)

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
