module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Excursion.Sum

/-! Sum both times with the original window measure. Flatness of
the row supplies the small factor after the second time is localized. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Qualification
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Threshold (axial)
open Record.Contact (Annulus unit window region around around_mem around_card cube_upper clock)
open Current.Twist.Row.Aperture.Excursion (Good pairFactor pairFactor_pos)
open scoped ENNReal Classical

variable {V : Annulus} {N i j k : ℕ} {C H : ℝ} {x y : Site} (τ : Length.Band)
local notation "ν" => XY.freeState τ

private theorem endpoint_sum
    (hp : ∀ e ∈ window j,
      (∑' v, ∑' w, ∑' r, entry τ V N j (2*2^i) H x y e v w r) ≤
        ENNReal.ofReal (C * axial ν (2^j) * amplitude ν (2^j)^2)) :
    (∑ e ∈ window j, ∑' v, ∑' w, ∑' r,
      ENNReal.ofReal (unit ν j) * entry τ V N j (2*2^i) H x y e v w r) ≤
      if y ∈ around x (2*2^i) then ENNReal.ofReal (C * amplitude ν (2^j)^2) else 0 := by
  split
  · simp only [ENNReal.tsum_mul_left,← Finset.mul_sum]
    refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ hp) _).trans_eq ?_
    rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (unit_pos τ _).le]
    have ha := (Length.Return.Active.band τ).axial_pos (2^j)
    have hc : 0 < ((window j).card : ℝ) :=
      pos_of_mul_pos_left (inv_pos.mp (unit_pos τ j)) ha.le
    congr 1
    rw [unit]
    field_simp
  · rename_i hy
    have hd : ¬ dist x y ≤ 2 * (2:ℝ)^i := by
      simpa only [around_mem,dist_eq_norm,norm_sub_rev x y,Nat.cast_mul,Nat.cast_two,Nat.cast_pow]
        using hy
    have he (e : Site × Site) (v w r : List ↥(box N)) :
        entry τ V N j (2*2^i) H x y e v w r = 0 := by
      unfold entry
      split <;> simp [Good,hd]
    simp [he]

private theorem inner_sum
    (hp : ∀ y ∈ region V j, ∀ e ∈ window j,
      (∑' v, ∑' w, ∑' r, entry τ V N j (2*2^i) H x y e v w r) ≤
        ENNReal.ofReal (C * axial ν (2^j) * amplitude ν (2^j)^2)) :
    (∑ y ∈ region V j, ∑ e ∈ window j, ∑' v, ∑' w, ∑' r,
      ENNReal.ofReal (unit ν j) * entry τ V N j (2*2^i) H x y e v w r) ≤
      ↑(box (2*2^i)).card * ENNReal.ofReal (C * amplitude ν (2^j)^2) := by
  refine (Finset.sum_le_sum fun y hy => endpoint_sum τ (hp y hy)).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_left
  have hs : (region V j).filter (fun y => y ∈ around x (2*2^i)) ⊆ around x (2*2^i) :=
    fun _ h => (Finset.mem_filter.mp h).2
  exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans_eq (around_card ..))

theorem sum_point (hC : 0 < C)
    (hp : ∀ x ∈ region V j, ∀ y ∈ region V j, ∀ e ∈ window j,
      (∑' v, ∑' w, ∑' r, entry τ V N j (2*2^i) H x y e v w r) ≤
        ENNReal.ofReal (C * axial ν (2^j) * amplitude ν (2^j)^2)) :
    mass τ V N j (2*2^i) H ≤ ENNReal.ofReal
      (pairFactor V * C * ((2:ℝ)^j)^3 * ((2:ℝ)^i)^3 * amplitude ν (2^j)^2) := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun x hx => inner_sum τ (hp x hx))).trans ?_
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := cube_upper (V.C+2) (t := 2^j) (one_le_pow₀ one_le_two)
  have h₂ := cube_upper 2 (t := 2^i) (one_le_pow₀ one_le_two)
  rw [Nat.cast_pow,Nat.cast_two] at h₁
  norm_num at h₂
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ C * amplitude ν (2^j)^2)) (by positivity) (by positivity)).trans_eq ?_
  unfold pairFactor
  ring

theorem amplitude_drop (hH : 0 < H) (hk : k ≤ j)
    (hw : weight τ j ≤ H * weight τ (j-k)) :
    (2:ℝ)^k * amplitude ν (2^j) ≤ Real.sqrt H * amplitude ν (2^(j-k)) := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,mul_pow,Real.sq_sqrt hH.le]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (one_le_pow₀ one_le_two : (1:ℝ) ≤ 2^k) (show 2 ≤ 3 by decide)) (sq_nonneg _)).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^(j-k))^3)
  rw [← mul_assoc,← mul_pow,← pow_add,Nat.sub_add_cancel hk,mul_left_comm _ H]
  exact hw

theorem normalize_marks (hH : 0 < H)
    (hC : 0 < C) (hk : k ≤ j) (hw : weight τ j ≤ H * weight τ (j-k))
    {ε : ℝ} (hs : pairFactor V * C * Real.sqrt H ≤ (2:ℝ)^k * ε) :
    pairFactor V * C * ((2:ℝ)^j)^3 * ((2:ℝ)^(j-k))^3 * amplitude ν (2^j)^2 ≤
      ε * clock ν j * clock ν (j-k) := by
  have hF := pairFactor_pos V
  have ha := (Length.Return.Active.band τ).amplitude_pos (2^j)
  have hd := amplitude_drop τ hH hk hw
  have hm : pairFactor V * C * amplitude ν (2^j) ≤ ε * amplitude ν (2^(j-k)) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs ((Length.Return.Active.band τ).amplitude_pos _).le
  have hu := mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ ((2:ℝ)^j)^3 * ((2:ℝ)^(j-k))^3 * amplitude ν (2^j))
  unfold clock
  convert hu using 1 <;> ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion
end
