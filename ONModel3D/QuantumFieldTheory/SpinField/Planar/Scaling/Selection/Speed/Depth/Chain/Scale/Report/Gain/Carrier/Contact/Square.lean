module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Plane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! A smooth sum over a cube of cells contracts in mean square. Up to
the fourth order the autocorrelation of the weights agrees with a sum
of functions of one coordinate, and those are orthogonal to a covariance
without plane sums. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Finset

/-- Up to functions of one coordinate the weights are of fourth order. -/
private theorem rest_bound {N x c σ : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (hσ : 0 < σ) (hσ' : σ < 1)
    (hc : 0 ≤ c) (hc' : c ≤ 4*N) {r : Fin 3 → ℝ} (h₀ : ∀ j, 0 ≤ r j) (h₁ : ∀ j, r j ≤ 4*N)
    (h₂ : ∀ j, r j ≤ 4*N*(x/N)^2) :
    |c*(r 0*r 1 + r 0*r 2 + r 1*r 2) - r 0*r 1*r 2| ≤ 256*(N^(-σ)*x^(3+σ)) := by
  let y := x/N
  have hy : 0 ≤ y := div_nonneg hx hN.le
  let m := min 1 (y^2)
  have hm : 0 ≤ m := le_min zero_le_one (sq_nonneg _)
  have hm' : m ≤ 1 := min_le_left _ _
  have hr (j : Fin 3) : r j ≤ 4*N*m := by
    rcases min_choice 1 (y^2) with h | h
    · rw [show m = 1 from h,mul_one]
      exact h₁ j
    · rw [show m = y^2 from h]
      exact h₂ j
  have hp (i j : Fin 3) : r i*r j ≤ (4*N*m)*(4*N*m) :=
    mul_le_mul (hr i) (hr j) (h₀ j) (by positivity)
  have hp' (i j : Fin 3) : 0 ≤ r i*r j := mul_nonneg (h₀ i) (h₀ j)
  have ht : r 0*r 1*r 2 ≤ (4*N*m)*(4*N*m)*(4*N) :=
    mul_le_mul (hp 0 1) (h₁ 2) (h₀ 2) (by positivity)
  have hs : c*(r 0*r 1 + r 0*r 2 + r 1*r 2) ≤ (4*N)*(3*((4*N*m)*(4*N*m))) :=
    mul_le_mul hc' (by linarith only [hp 0 1,hp 0 2,hp 1 2])
      (by linarith only [hp' 0 1,hp' 0 2,hp' 1 2]) (by positivity)
  have h₃ : 0 ≤ c*(r 0*r 1 + r 0*r 2 + r 1*r 2) :=
    mul_nonneg hc (by linarith only [hp' 0 1,hp' 0 2,hp' 1 2])
  have h₄ : 0 ≤ r 0*r 1*r 2 := mul_nonneg (hp' 0 1) (h₀ 2)
  have h₅ : m*m ≤ y^(3+σ) := by
    rcases le_total y 1 with h | h
    · have h₆ : m*m ≤ y^2*y^2 := mul_le_mul (min_le_right _ _) (min_le_right _ _) hm (sq_nonneg _)
      refine h₆.trans ?_
      rw [show y^2*y^2 = y^(4:ℝ) by rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]; ring]
      exact Real.rpow_le_rpow_of_exponent_ge' hy h (by linarith only [hσ]) (by linarith only [hσ'])
    · exact ((mul_le_mul hm' hm' hm zero_le_one).trans_eq (one_mul 1)).trans (Real.one_le_rpow h (by linarith only [hσ]))
  have h₆ : N^3*y^(3+σ) = N^(-σ)*x^(3+σ) := by
    rw [show y = x/N from rfl,Real.div_rpow hx hN.le,Real.rpow_add hN,Real.rpow_neg hN.le,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    field_simp
  have h₇ : N^3*(m*m) ≤ N^3*y^(3+σ) := mul_le_mul_of_nonneg_left h₅ (by positivity)
  rw [h₆] at h₇
  have h₈ : (4*N)*(3*((4*N*m)*(4*N*m))) = 192*(N^3*(m*m)) := by ring
  have h₉ : (4*N*m)*(4*N*m)*(4*N) = 64*(N^3*(m*m)) := by ring
  rw [h₈] at hs
  rw [h₉] at ht
  have h₁₀ : 0 ≤ N^3*(m*m) := by positivity
  rw [abs_le]
  constructor <;> linarith only [hs,ht,h₃,h₄,h₇,h₁₀]

/-- Smooth sums over a block of cells contract in mean square when the
covariance decays fast and has no plane sums. -/
theorem smooth_square {d σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hd : σ < 2*d-6) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (C : Site → ℝ) (A : ℝ), (∀ e, |C e| ≤ A*(1 + ‖e‖)^(-(2*d))) →
      (∀ j t, ∑' e : ↥(plane j t), C e.val = 0) → ∀ n : ℕ,
      |∑ i : Quad n, ∑ i' : Quad n, (((box n).card:ℝ)^6)⁻¹ * C (place i' - place i)| ≤
        B*A*(2*n+1)^(-σ) := by
  let r := 2*d-3-σ
  have hr : 3 < r := by simp only [r]; linarith only [hd]
  have hs := summable_power hr
  refine ⟨256*∑' e : Site, (1 + ‖e‖)^(-r),mul_nonneg (by norm_num)
    (tsum_nonneg fun e => Real.rpow_nonneg (by positivity) _),fun C A hC hP n => ?_⟩
  have hsC : Summable C := summable_decay (by linarith only [hd,hσ]) hC
  let N : ℝ := 2*n+1
  have hN : 0 < N := by positivity
  let c := overlap n 0
  have hc : 0 ≤ c := overlap_nonneg n 0
  have hc' : c ≤ 4*N := overlap_start n
  let f (t : ℤ) : ℝ := c^2*overlap n t - 2/3*c^3
  have hf (t : ℤ) : |f t| ≤ c^2*c + 2/3*c^3 := by
    have h₁ : c^2*overlap n t ≤ c^2*c := mul_le_mul_of_nonneg_left (overlap_le n t) (sq_nonneg _)
    have h₂ : 0 ≤ c^2*overlap n t := mul_nonneg (sq_nonneg _) (overlap_nonneg n t)
    have h₃ : 0 ≤ c^3 := pow_nonneg hc 3
    simp only [f,abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,show c^2*c = c^3 by ring]
  have hq (j : Fin 3) := plane_orthogonal hsC (hP j) hf
  let D (e : Site) : ℝ := ((∏ j, overlap n (e j)) - (f (e 0) + f (e 1) + f (e 2))) * C e
  have hD (e : Site) : |D e| ≤ 256*(A*N^(-σ))*(1 + ‖e‖)^(-r) := by
    have hx : 0 ≤ ‖e‖ := norm_nonneg e
    have h₁ : (∏ j, overlap n (e j)) - (f (e 0) + f (e 1) + f (e 2)) =
        c*((c - overlap n (e 0))*(c - overlap n (e 1)) + (c - overlap n (e 0))*(c - overlap n (e 2)) +
          (c - overlap n (e 1))*(c - overlap n (e 2))) -
          (c - overlap n (e 0))*(c - overlap n (e 1))*(c - overlap n (e 2)) := by
      rw [Fin.prod_univ_three]
      simp only [f]
      ring
    have h₂ := rest_bound (r := fun j => c - overlap n (e j)) hN hx hσ hσ' hc hc'
      (fun j => sub_nonneg.mpr (overlap_le n (e j)))
      (fun j => (sub_le_self _ (overlap_nonneg n (e j))).trans hc') fun j => by
        refine (overlap_flat n (e j)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h := norm_le_pi_norm e j
        rw [Int.norm_eq_abs] at h
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h hN.le) 2
    rw [← h₁] at h₂
    have h₃ : ‖e‖^(3+σ) ≤ (1 + ‖e‖)^(3+σ) :=
      Real.rpow_le_rpow hx (by linarith only) (by linarith only [hσ])
    have h₄ : (0:ℝ) ≤ N^(-σ) := Real.rpow_nonneg hN.le _
    have h₅ : (1 + ‖e‖)^(3+σ)*(1 + ‖e‖)^(-(2*d)) = (1 + ‖e‖)^(-r) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      simp only [r]
      ring
    have h₆ : |D e| ≤ 256*(N^(-σ)*(1 + ‖e‖)^(3+σ))*(A*(1 + ‖e‖)^(-(2*d))) := by
      rw [abs_mul]
      refine mul_le_mul (h₂.trans ?_) (hC e) (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ h₄) (by norm_num)
    rw [← h₅]
    exact h₆.trans_eq (by ring)
  have hDs : Summable D := Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hD
    (hs.mul_left _))
  have h₁ : ∑' e : Site, (∏ j, overlap n (e j)) * C e = ∑' e, D e := by
    have h₂ := (hq 0).1.add ((hq 1).1.add (hq 2).1)
    have h₃ := hDs.tsum_add h₂
    rw [(hq 0).1.tsum_add ((hq 1).1.add (hq 2).1),(hq 1).1.tsum_add (hq 2).1,(hq 0).2,(hq 1).2,
      (hq 2).2,add_zero,add_zero,add_zero] at h₃
    rw [← h₃]
    exact tsum_congr fun e => by simp only [D]; ring
  rw [square_overlap,h₁]
  have h₂ : |∑' e, D e| ≤ ∑' e : Site, 256*(A*N^(-σ))*(1 + ‖e‖)^(-r) := by
    have h₃ := norm_tsum_le_tsum_norm hDs.norm
    exact h₃.trans (hDs.norm.tsum_le_tsum hD (hs.mul_left _))
  rw [tsum_mul_left] at h₂
  exact h₂.trans_eq (by simp only [N]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
