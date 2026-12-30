module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment.Sixth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Truncation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring

/-! The second moment of a wall reading from its first moments on all
smaller walls. The last geometric scale with a buffer is chosen first and
the projection to the final wall costs one pin. The bound is linear in
the size of the observable and common to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment

open Critical hiding cross
open MeasureTheory Filter
open Stress Stress.Fixed.Construction.Displacement
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.Displacement.Posterior (Local total total_local size size_pos
  normalized reading grow factor factor_pos reach reach_le spending spending_pos power_twice magnitude)
open Bond.Single.History.Moment (source_local)
open Detect (Coupling freeCube prediction prediction_wall prediction_smul prediction_nonneg
  prediction_le_integral gibbsAverage gibbsAverage_tower bounded_update)
open Detect.Displacement.Report (wall)
open Detect.Displacement.Posterior (Costs normMoment normMoment_nonneg normMoment_smul power_wall
  Band level level_le wall_linear wall_coeff normalized_grow)
open QFTInfra.LatticeMaximalCorrelation (shift)

open Stress.Fixed.Construction.Displacement.Odd (width)

variable {ρ C A : ℝ} {b : ℕ}

private def buffer : ℕ := 64 * 2 * 16^11 * 2

private theorem scale {r N : ℕ} (hr : 0 < r) (hN : buffer * r ≤ N) (d : ℕ) :
    ∃ n : ℕ, let s := width d ^ n * r
             r ≤ s ∧ s ≤ N ∧ 64 * (2 * reach (2*s)) ≤ N ∧ N ≤ buffer * width d * s := by
  have hw : 1 < width d := Stress.Fixed.Construction.Displacement.Odd.width_ge d
  have hp : 0 < buffer * r := Nat.mul_pos (by decide) hr
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    ((one_le_div (Nat.cast_pos.mpr hp : (0:ℝ) < _)).mpr (Nat.cast_le.mpr hN))
    (show (1:ℝ) < width d by exact_mod_cast hw)
  have hl : width d ^ n * (buffer*r) ≤ N := by
    exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp hn
  have hu : N ≤ width d ^ (n+1) * (buffer*r) := by
    exact_mod_cast ((div_lt_iff₀ (Nat.cast_pos.mpr hp)).mp hn').le
  have hs : buffer * (width d ^ n * r) ≤ N := by
    rwa [Nat.mul_left_comm]
  refine ⟨n,Nat.le_mul_of_pos_left _ (pow_pos (by omega) _),
    (Nat.le_mul_of_pos_left _ (by decide : 0 < buffer)).trans hs,?_,?_⟩
  · simpa only [buffer,reach,Nat.mul_assoc] using hs
  · exact hu.trans_eq (by rw [pow_succ']; ring)

private theorem unit_second (hC : 0 < C) (hA : 0 < A) (hρ₀ : 0 < ρ) (hρ : ρ < 3) (hb : 2 ≤ b) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, Coupling β → Costs β b C A →
      ∀ r N : ℕ, b ≤ r → D*r ≤ N → ∀ X : Observable, Local r X → (∀ σ, |X σ| ≤ 1) →
      (∀ s : ℕ, r ≤ s → s ≤ N → prediction β X s ≤ ((r:ℝ)/s)^ρ) →
        ∫ σ, wall β N X σ^2 ∂(freeCube β N).toMeasure ≤ (B * ((r:ℝ)/N)^ρ)^2 := by
  obtain ⟨d,L,hL,h⟩ := sixth_uniform hC hA hρ zero_lt_one b
  let W : ℝ := ((buffer * width d : ℕ) : ℝ)
  have hw : 0 < W := Nat.cast_pos.mpr (Nat.mul_pos (by decide)
    (zero_lt_one.trans (show 1 < width d from Stress.Fixed.Construction.Displacement.Odd.width_ge d)))
  let E := max 1 (C * (C * (L * W^ρ)^6))
  have hE : 1 ≤ E := le_max_left _ _
  refine ⟨buffer,by decide,2 * E,by positivity,?_⟩
  intro β _ hc r N hr hN X hX hK hP
  have hr' : 0 < r := by omega
  obtain ⟨n,hs,hs',hm,hm'⟩ := scale hr' hN d
  let s := width d ^ n * r
  let m := 2 * reach (2*s)
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (hr'.trans_le hs)
  have hN₀ : 0 < (N:ℝ) := hs₀.trans_le (Nat.cast_le.mpr hs')
  have hw' : (N:ℝ) ≤ W * s := by
    unfold W s
    exact_mod_cast hm'
  have ht : ((r:ℝ)/s)^ρ ≤ W^ρ * ((r:ℝ)/N)^ρ := by
    rw [← Real.mul_rpow hw.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hρ₀.le
    rw [← mul_div_assoc,div_le_div_iff₀ hs₀ hN₀]
    exact (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg r)).trans_eq (by ring)
  have hreach : 2*s ≤ reach (2*s) := reach_le _
  have hrm : r ≤ m := hs.trans (by unfold m s at *; omega)
  have hmN : 64*m ≤ N := hm
  have h₁ := h β inferInstance hc r n hr X hX hK fun j hj hj' => by
    rw [one_mul]
    exact hP j hj (hj'.trans hs')
  have hl : Local m X := hX.mono hrm
  have hw₁ : Local m (wall β m X) := Detect.Displacement.Posterior.Local.wall (β := β) hl (by omega)
  have htower : wall β N (wall β m X) = wall β N X :=
    gibbsAverage_tower (Cut.box_subset (by omega)) hX.bounded
  have h₂ : normMoment β N 6 (wall β N X) ≤ C * normMoment β m 6 (wall β m X) := by
    rw [← htower]
    refine (project (by omega : 0 < N) hw₁.bounded 5).trans ?_
    have h := hc.moment (by omega : b ≤ m) (by omega : 2*m ≤ N)
      (Stress.Fixed.Construction.Displacement.origin_mem N) hw₁ 6
    rwa [QFTInfra.LatticeMaximalCorrelation.shift_zero] at h
  let a := ((r:ℝ)/N)^ρ
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hr') hN₀) _
  have h₃ : normMoment β N 6 (wall β N X) ≤ (E * a)^6 := by
    refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ hC.le).trans ?_)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (mul_le_mul_of_nonneg_left ht hL.le) 6) hC.le) hC.le).trans ?_
    rw [mul_pow E]
    calc
      _ = C * (C * (L * W^ρ)^6) * a^6 := by unfold a; ring
      _ ≤ E^6 * a^6 := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_self_pow₀ hE (by decide))) (by positivity)
  have hEa : 0 < E * a := by positivity
  let Y := wall β N X
  have hY : Local N Y := Detect.Displacement.Posterior.Local.wall (β := β) (hX.mono (by omega)) (by omega)
  have hi (k : ℕ) := Detect.Displacement.Posterior.Local.int_pow (β := β) hY N k
  have h₄ : ∫ σ, |Y σ|^2 ∂(freeCube β N).toMeasure ≤ (E*a)^2 + (E*a)^2 := by
    have hp (σ) : |Y σ|^2 ≤ (E*a)^2 + ((E*a)^4)⁻¹ * |Y σ|^6 := by
      rcases le_total |Y σ| (E*a) with hle | hle
      · exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans
          (le_add_of_nonneg_right (by positivity))
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [le_inv_mul_iff₀ (by positivity)]
      calc
        _ ≤ |Y σ|^4 * |Y σ|^2 := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hEa.le hle 4) (by positivity)
        _ = _ := by ring
    have hh := integral_mono (μ := (freeCube β N).toMeasure) (hi 2)
      ((integrable_const ((E*a)^2)).add ((hi 6).const_mul ((E*a)^4)⁻¹)) hp
    simp only [Pi.add_apply] at hh
    rw [integral_add (integrable_const _) ((hi 6).const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul] at hh
    refine hh.trans (add_le_add_right ?_ _)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h₃.trans_eq (by ring)
  simp only [sq_abs] at h₄
  refine h₄.trans ?_
  rw [mul_assoc,mul_pow]
  linarith only [sq_nonneg (E*a)]

/-- The wall reading of a bounded local observable with a record of first
moments. The constants are chosen before the row and the observable. -/
theorem second (hρ₀ : 0 < ρ) (hρ : ρ < 3) :
    ∃ r₀ D : ℕ, 0 < r₀ ∧ 0 < D ∧ ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, Coupling β →
      ∀ r N : ℕ, r₀ ≤ r → D*r ≤ N → ∀ (X : Observable) (K : ℝ), 0 < K → Local r X →
      (∀ σ, |X σ| ≤ K) →
      (∀ s : ℕ, r ≤ s → s ≤ N → prediction β X s ≤ K * ((r:ℝ)/s)^ρ) →
        ∫ σ, gibbsAverage β (box (N-1)) X σ^2 ∂(freeCube β N).toMeasure ≤
          (B * (K * ((r:ℝ)/N)^ρ))^2 := by
  obtain ⟨b,C,A,hc⟩ := Detect.Displacement.Posterior.costs Current.bounded_twist
  have hh := hc NonGaussian.betaChi ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  obtain ⟨D,hD,B,hB,h⟩ := unit_second hh.pos hh.exterior_pos hρ₀ hρ hh.lower
  refine ⟨b,D,by have := hh.lower; omega,hD,B,hB,?_⟩
  intro β hβ r N hr hN X K hK hX hb hp
  have h₁ := h β hβ (hc β hβ) r N hr hN (K⁻¹ • X) (hX.smul _) (fun σ => ?_) fun s hs hs' => ?_
  · have he : wall β N (K⁻¹ • X) = K⁻¹ • wall β N X := wall_coeff _ _ _
    rw [he] at h₁
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow] at h₁
    rw [integral_const_mul,inv_pow,inv_mul_le_iff₀ (by positivity)] at h₁
    exact h₁.trans_eq (by ring)
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hK),inv_mul_le_iff₀ hK,mul_one]
    exact hb σ
  rw [prediction_smul,abs_of_pos (inv_pos.mpr hK),inv_mul_le_iff₀ hK]
  exact hp s hs hs'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment
end
