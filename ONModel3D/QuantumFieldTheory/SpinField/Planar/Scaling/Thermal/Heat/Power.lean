module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Weighted

/-! Pay each contraction in the magnetic pairing inequality by the
nearest-point distances of its own two legs. Only the short-distance
upper exponent of the heated two-point function enters this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point Config)
open Reheat (kernel profile)

/-- The two-point cost after assigning one power to each leg. -/
def PairCost (P : FieldLaw 2) (Δ C : ℝ) : Prop :=
  ∀ x : Point 2, x ≠ 0 → ∀ d e : ℝ, d ∈ Set.Ioc 0 1 → e ∈ Set.Ioc 0 1 →
    d ≤ ‖x‖ → e ≤ ‖x‖ → d ^ Δ * e ^ Δ * kernel P x ≤ C

variable {P : FieldLaw 2} {η Δ C : ℝ}

/-- The strict margin makes a choice below `3/4` possible, leaving
room for two copies of the same magnetic table. -/
theorem exponent (hη : 0 < η) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < 3/4 ∧ 3/2-η ≤ 2*Δ := by
  obtain ⟨Δ,hl,hu⟩ := exists_between
    (show max 0 ((3/2-η)/2) < (3:ℝ)/4 by rw [max_lt_iff]; constructor <;> linarith)
  exact ⟨Δ, (le_max_left _ _).trans_lt hl, hu, by linarith [(le_max_right _ _).trans_lt hl]⟩

theorem pairCost_of_strict (hg : Reheat.Strict (profile P) η)
    (hr : ∀ x : Point 2, x ≠ 0 → kernel P x = profile P (radius x))
    (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ) : ∃ C > (0 : ℝ), PairCost P Δ C := by
  obtain ⟨A,hA,ha⟩ := hg.relative.ratio
  obtain ⟨_,D,_,hD,hd⟩ := hg.growth
  have hA₀ := zero_lt_one.trans_le hA
  have hg₁ := hg.positive 1 zero_lt_one
  refine ⟨A * D * profile P 1, by positivity, ?_⟩
  intro x hx d e h₁ h₂ hdx hex
  let b := max d e
  have hb : 0 < b := h₁.1.trans_le (le_max_left _ _)
  have hb₁ : b ≤ 1 := max_le h₁.2 h₂.2
  have hbx := (max_le hdx hex).trans (norm_le_radius x)
  have hu := (ha b (radius x) hb hbx).1
  have ht := (hd b 1 hb hb₁).2
  have hp : (1/b) ^ (3/2-η) ≤ (1/b) ^ (2*Δ) :=
    Real.rpow_le_rpow_of_exponent_le ((one_le_div hb).mpr hb₁) he
  have h₀ := hg.positive (radius x) (radius_pos hx)
  rw [hr _ hx]
  calc
    _ ≤ b ^ Δ * b ^ Δ * profile P (radius x) := mul_le_mul_of_nonneg_right
        (mul_le_mul (Real.rpow_le_rpow h₁.1.le (le_max_left _ _) hΔ.le)
          (Real.rpow_le_rpow h₂.1.le (le_max_right _ _) hΔ.le)
          (Real.rpow_nonneg h₂.1.le _) (by positivity)) h₀.le
    _ ≤ b ^ Δ * b ^ Δ * (A * (D * (1/b) ^ (2*Δ) * profile P 1)) :=
      mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
        (ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hD.le) hg₁.le))
        hA₀.le)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hb, ← two_mul, one_div, Real.inv_rpow hb.le]
      have hb' := Real.rpow_pos_of_pos hb (2*Δ)
      field_simp

namespace Component

/-- Factors may be smaller than the truncated nearest-neighbor
distances. This allows common factors for several magnetic words. -/
structure Distances {n : ℕ} (y : Config 2 n) (d : Fin n → ℝ) : Prop where
  interval : ∀ i, d i ∈ Set.Ioc 0 1
  lower : ∀ i j, i ≠ j → d i ≤ dist (y i) (y j)

variable {n : ℕ} {y : Config 2 n} {d : Fin n → ℝ}

theorem Distances.injective (h : Distances y d) : Function.Injective y := by
  intro i j he
  by_contra hij
  exact ((h.interval i).1.trans_le (h.lower i j hij)).ne (dist_eq_zero.mpr he).symm

theorem Distances.cost (h : Distances y d) (hc : PairCost P Δ C) (i j : Fin n) (hij : i ≠ j) :
    d i ^ Δ * d j ^ Δ * kernel P (y j - y i) ≤ C := by
  refine hc _ (sub_ne_zero.mpr (h.injective.ne hij.symm)) _ _ (h.interval i) (h.interval j) ?_ ?_
  · rw [← dist_eq_norm, dist_comm]
    exact h.lower i j hij
  · rw [← dist_eq_norm]
    exact h.lower j i hij.symm

end Component

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
