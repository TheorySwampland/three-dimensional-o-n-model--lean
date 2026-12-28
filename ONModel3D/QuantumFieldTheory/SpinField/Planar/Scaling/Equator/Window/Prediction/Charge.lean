module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Increment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Summing the individual costs only uses the combined precision of the channels at each lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open Finset
open NonGaussian.Charge.Tail (radius radius_le)

namespace Profile

variable {G : ℕ → ℝ} {C ν : ℝ} {s t R : ℕ}
    {ι : Type} [Fintype ι] {M : ℝ} {b : ι → ℝ} {p : ι → Site}

private theorem fiber {x z : Site} (A : Finset ι) (_hm : 0 ≤ M)
    (hb : ∀ y, ∑ k ∈ univ.filter (fun k => p k = y), b k^2 ≤ M) :
    ∑ k ∈ A.filter (fun k => p k - x = z), b k^2 ≤ M := by
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => sq_nonneg _)).trans (hb (z+x))
  exact fun k hk => mem_filter.mpr ⟨mem_univ _,sub_eq_iff_eq_add.mp (mem_filter.mp hk).2⟩

theorem charge (h : Profile G C ν) (hm : 0 ≤ M)
    (hb : ∀ y, ∑ k ∈ univ.filter (fun k => p k = y), b k^2 ≤ M) (x : Site) (t : ℕ) :
    ∑ k, (if radius (p k - x) ≤ t/2 then (b k * G (radius (p k - x)/4)^2/G t)^2
      else 0) ≤ sumCost C ν * M * (((t:ℝ)+1)^3 * G t^2) := by
  classical
  let A := univ.filter (fun k => radius (p k - x) ≤ t/2)
  let f (k : ι) := (b k * G (radius (p k - x)/4)^2/G t)^2
  have hp : ∀ k ∈ A, p k - x ∈ box t := fun k hk =>
    radius_le.mp ((mem_filter.mp hk).2.trans (Nat.div_le_self _ _))
  have ha (z : Site) :
      ∑ k ∈ A.filter (fun k => p k - x = z), f k ≤ M * G (radius z/4)^4 / G t^2 := by
    let B := A.filter (fun k => p k - x = z)
    have he : ∑ k ∈ B, f k = ∑ k ∈ B, b k ^ 2 * (G (radius z / 4)^4 / G t^2) := by
      apply sum_congr rfl
      intro k hk
      unfold f
      rw [(mem_filter.mp hk).2]
      ring
    rw [show A.filter (fun k => p k - x = z) = B from rfl,he,← sum_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (fiber A hm hb) (by positivity)
  rw [← sum_filter]
  change ∑ k ∈ A, f k ≤ _
  rw [← sum_fiberwise_of_maps_to (g := fun k => p k - x) hp]
  refine (sum_le_sum (s := box t) fun z _ => ha z).trans ?_
  rw [← sum_div,← mul_sum]
  have hg := h.pos t
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.lattice_sum t) hm) (sq_nonneg _)).trans_eq ?_
  field_simp

def tolerance (C ν : ℝ) : ℝ :=
  min (1 / C^6) (1 / (2 * (1+price) * sumCost C ν * C^2))

theorem tolerance_pos (h : Profile G C ν) : 0 < tolerance C ν := by
  have hc := zero_lt_one.trans_le h.one
  have hu := h.sumCost_pos
  have hp := price_nonneg
  unfold tolerance
  positivity

def precision (G : ℕ → ℝ) (C ν : ℝ) (R : ℕ) :=
  tolerance C ν / (((R:ℝ)+1)^3 * G R^2)

theorem precision_pos (h : Profile G C ν) (R : ℕ) : 0 < precision G C ν R :=
  div_pos h.tolerance_pos (by have := h.pos R; positivity)

theorem precision_scale (h : Profile G C ν) (ht : t ≤ R) :
    precision G C ν R * (((t:ℝ)+1)^3 * G t^2) ≤ tolerance C ν * C^2 := by
  have hp := h.precision_pos R
  refine (mul_le_mul_of_nonneg_left (h.growth ht) hp.le).trans_eq ?_
  rw [mul_comm (C^2), ← mul_assoc, precision, div_mul_cancel₀ _ (by have := h.pos R; positivity)]

theorem precision_cap (h : Profile G C ν) (ht : t ≤ R) :
    precision G C ν R ≤ G t^2 := by
  have hc := zero_lt_one.trans_le h.one
  have hg := h.pos t
  have hu : tolerance C ν * C^6 ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hv := mul_le_mul_of_nonneg_right (h.precision_scale ht) (pow_nonneg hc.le 4)
  apply le_of_mul_le_mul_right _ (show 0 < ((t:ℝ)+1)^3 * G t^2 * C^4 by positivity)
  linarith only [h.floor t,hv,hu]

theorem precision_le_one (h : Profile G C ν) (R : ℕ) : precision G C ν R ≤ 1 := by
  have hp := h.precision_scale (Nat.zero_le R)
  rw [Nat.cast_zero,zero_add,one_pow,one_mul] at hp
  have hc := zero_lt_one.trans_le h.one
  have hu : tolerance C ν * C^6 ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  exact (le_mul_of_one_le_right (h.precision_pos R).le (one_le_pow₀ h.initial)).trans
    (hp.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 2 ≤ 6))
      h.tolerance_pos.le).trans hu))

theorem spent (h : Profile G C ν) (ht : t ≤ R) :
    (1+price) * (sumCost C ν * precision G C ν R * (((t:ℝ)+1)^3 * G t^2)) ≤ 1/2 := by
  have hp := price_nonneg
  have hc := zero_lt_one.trans_le h.one
  have hs := h.sumCost_pos
  have hu : tolerance C ν * (2 * (1+price) * sumCost C ν * C^2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hv := mul_le_mul_of_nonneg_left (h.precision_scale ht)
    (show 0 ≤ (1+price) * sumCost C ν by positivity)
  linarith only [hu,hv]

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
