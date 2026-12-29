module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Remote.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Remote.Layer
import Mathlib.Tactic.FieldSimp

/-! The finite initial segment is paid by the physical high band and the
remaining geometric tail by the true exterior localization estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit Stress
open Letter.Packet.Field
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (Band)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

private theorem tail_bound {P : ℕ → ℝ} (hP : ∀ j, 0 ≤ P j)
    {s R W V : ℝ} (hs : 0 < s) (hs' : s < 1) (hR : 0 ≤ R) (hW : 0 ≤ W)
    {k J : ℕ} (hgeo : ∀ j ≥ J, P j ≤ R * Orbit.weight k j * s^j * W)
    (hV : (∑' j : ℕ, Orbit.weight k (j+J) * s^(j+J)) ≤ V) :
    Summable P ∧ (∑' j : ℕ, P (j+J)) ≤ R*V*W := by
  let u := fun j : ℕ => Orbit.weight k (j+J) * s^(j+J)
  have hu : Summable u := (summable_nat_add_iff J).mpr (Orbit.weight_sum k hs hs')
  have hbound (j : ℕ) : P (j+J) ≤ R*u j*W := by
    rw [show R*u j*W = R*Orbit.weight k (j+J)*s^(j+J)*W by
      dsimp only [u]; ac_rfl]
    exact hgeo _ (by omega)
  have hru := (hu.mul_left R).mul_right W
  have ht := Summable.of_nonneg_of_le (fun j => hP (j+J)) hbound hru
  refine ⟨(summable_nat_add_iff J).mp ht,(ht.tsum_le_tsum hbound hru).trans ?_⟩
  calc
    (∑' j, R*u j*W) = R*(∑' j, u j)*W := ((hu.mul_left R).tsum_mul_right W).trans
      (congrArg (· * W) (hu.tsum_mul_left R))
    _ ≤ R*V*W := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hR) hW

set_option maxHeartbeats 900000 in
theorem remote_size (k p : ℕ) (hp : 2 ≤ p) (l : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ n D : ℕ, 16*(n+1) ≤ D → ∀ f : (↥(box n) → A) → ℝ,
      (v.cylinder f).read v.system ∈
        (Band (magneticExtension (normalizedKernel Q)) Δ (((l+3*(k+1):ℕ):ℝ)*(p:ℝ)))ᗮ →
      let Y : Hilbert v.q := condExpL2 ℝ ℝ (exterior_le (A := A) D)
        ((Hilbert.tests v.q).expand (box n) f)
      Moment.size v.fixed k p Y ≤
        C * (16*((n:ℝ)+1))^(l+3*(k+1)) * ‖f‖ / (D:ℝ)^l := by
  obtain ⟨L,hL,C,_,r,hr,hr',hspatial⟩ := remote_spatial v
  let s := r^((p:ℝ)⁻¹)
  have hpinv : 0 < (p:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < p by omega))
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hs' : s < 1 := Real.rpow_lt_one hr.le hr' hpinv
  obtain ⟨V,hV,hVb⟩ := layer_geometric_tail hs hs' k l
  let C₀ := 2*(8*(L:ℝ))^(k+1)
  let C₁ := max 2 C * V
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)) hV
  refine ⟨C₀+C₁,add_nonneg hC₀ hC₁,?_⟩
  intro n D hD f hf Y
  have hnD : n ≤ D := by omega
  have hD₀ : 0 < D := by omega
  have hD₁ : (1:ℝ) ≤ D := by exact_mod_cast hD₀
  have hDp : 0 < (D:ℝ) := Nat.cast_pos.mpr hD₀
  let J := L*(D+1)^3
  let M := 16*((n:ℝ)+1)
  let g := l+3*(k+1)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hJ : (J:ℝ) ≤ (8*(L:ℝ))*(D:ℝ)^3 := by
    dsimp only [J]
    push_cast
    calc
      (L:ℝ)*((D:ℝ)+1)^3 ≤ (L:ℝ)*(2*(D:ℝ))^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
          (Nat.cast_nonneg _)
      _ = _ := by ring
  have hfront :
      ∑ j ∈ Finset.range J, Moment.price v.fixed k p Y j ≤ C₀*M^g*‖f‖/(D:ℝ)^l := by
    have h := remote_front v (a := (g:ℝ)) (Nat.cast_nonneg _) hD hp f hf k J
    rw [Real.rpow_neg hDp.le,Real.rpow_natCast,Real.rpow_natCast] at h
    refine h.trans ?_
    change 2*(J:ℝ)^(k+1) * (M^g * ((D:ℝ)^g)⁻¹ * ‖f‖) ≤ _
    calc
      _ ≤ 2*((8*(L:ℝ))*(D:ℝ)^3)^(k+1) * (M^g * ((D:ℝ)^g)⁻¹ * ‖f‖) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ _) (by norm_num))
          (mul_nonneg (mul_nonneg (pow_nonneg hM _) (inv_nonneg.mpr (pow_nonneg hDp.le _)))
            (norm_nonneg _))
      _ = C₀*M^g*‖f‖/(D:ℝ)^l := by
        rw [mul_pow,← pow_mul,show (D:ℝ)^g = (D:ℝ)^l * (D:ℝ)^(3*(k+1)) by
          rw [← pow_add]]
        dsimp only [C₀]
        field_simp
  have hgeo (j : ℕ) (hj : J ≤ j) :
      Moment.price v.fixed k p Y j ≤ max 2 C * Orbit.weight k j * s^j * ‖f‖ := by
    have h := exterior_layer_geometric (hk := v.fixed) D k p hp f
      (u := 1) zero_le_one hr J (fun j hj => by
        simpa only [mul_one] using hspatial n D hnD f j hj) j hj
    simpa only [max_self,mul_one] using h
  have hDJ : D ≤ J := by
    have h : D+1 ≤ (D+1)^3 := Nat.le_self_pow (by decide : 3 ≠ 0) (D+1)
    exact (Nat.le_succ D).trans (h.trans (Nat.le_mul_of_pos_left _ hL))
  have h₂ : 0 ≤ max 2 C := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)
  obtain ⟨hall,htail₀⟩ := tail_bound (fun _ => Moment.price_nonneg ..) hs hs' h₂
    (norm_nonneg f) hgeo (hVb D J hD₀ hDJ)
  have htail :
      (∑' j : ℕ, Moment.price v.fixed k p Y (j+J)) ≤ C₁*M^g*‖f‖/(D:ℝ)^l := by
    calc
      _ ≤ max 2 C * (V/(D:ℝ)^l) * ‖f‖ := htail₀
      _ = C₁*1*‖f‖/(D:ℝ)^l := by
        simp only [C₁,mul_one,div_eq_mul_inv]
        ac_rfl
      _ ≤ _ := by
        have hM' : 1 ≤ M := by dsimp only [M]; linarith only [Nat.cast_nonneg (α := ℝ) n]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ hM') hC₁)
            (norm_nonneg _)) (pow_nonneg hDp.le _)
  rw [Moment.size,← hall.sum_add_tsum_nat_add J]
  exact (add_le_add hfront htail).trans_eq (by rw [← add_div,← add_mul,← add_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
