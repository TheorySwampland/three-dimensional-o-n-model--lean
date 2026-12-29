module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Remote.Moment
import Mathlib.Tactic.Ring

/-! An exponentially localized exterior projection pays for the late
spatial layers. A volume-sized starting radius absorbs the volume cost
in the underlying second-moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit Filter
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

theorem exterior_layer_geometric (D k p : ℕ) (hp : 2 ≤ p)
    {T : Finset Site} (f : (↥T → A) → ℝ) {C u r : ℝ}
    (hu : 0 ≤ u) (hr : 0 < r) (J : ℕ)
    (h : ∀ j ≥ J, ‖(source hk).slice cubes j
        (condExpL2 ℝ ℝ (exterior_le (A := A) D) ((Hilbert.tests q).expand T f) :
          Hilbert q)‖ ≤ C*u*r^j*‖f‖) :
    let Y : Hilbert q := condExpL2 ℝ ℝ (exterior_le (A := A) D)
      ((Hilbert.tests q).expand T f)
    ∀ j ≥ J, Moment.price hk k p Y j ≤
      (max 2 C) * max 1 u * Orbit.weight k j * (r^((p:ℝ)⁻¹))^j * ‖f‖ := by
  intro Y j hj
  let R := r^((p:ℝ)⁻¹)
  let B := max 2 C * max 1 u
  have hB : 0 ≤ B := mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _))
    (zero_le_one.trans (le_max_left _ _))
  have hC' : C*u ≤ B := mul_le_mul (le_max_right _ _) (le_max_right _ _) hu
    ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _))
  have hB' : 2 ≤ B := (le_max_left (2:ℝ) C).trans
    (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _))
      (le_max_left 1 u))
  have hR : 0 ≤ R := Real.rpow_nonneg hr.le _
  have hRp : R^p = r := Real.rpow_inv_natCast_pow hr.le (by omega)
  let g := (source hk).slice cubes j Y
  have h2 : ‖g‖ ≤ (R^j)^p * (B*‖f‖) := by
    rw [pow_right_comm,hRp]
    refine (h j hj).trans ?_
    calc
      C*u*r^j*‖f‖ ≤ B*r^j*‖f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (pow_nonneg hr.le _))
          (norm_nonneg _)
      _ = r^j*(B*‖f‖) := by ring
  have hY : lpNorm Y (↑(2*p:ℕ)) q.toMeasure ≤ ‖f‖ := by
    have h := eLpNorm_le_of_ae_bound (p := (↑(2*p:ℕ)))
      (Lp.memLp Y).aestronglyMeasurable
      ((exterior_ae_bound D q f).mono fun σ hσ => (Real.norm_eq_abs _).trans_le hσ)
    rw [measure_univ,ENNReal.one_rpow,one_mul] at h
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  obtain ⟨hg,hg'⟩ := Moment.slice_moment hk j (exterior_memLp D q f (↑(2*p:ℕ))) (by omega)
  have hfast := Moment.dominated hp hg (mul_nonneg hB (norm_nonneg _)) (pow_nonneg hR _) h2
    (hg'.trans ((mul_le_mul_of_nonneg_left hY (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hB' (norm_nonneg _))))
  change Orbit.weight k j * lpNorm g p q.toMeasure ≤ _
  refine (mul_le_mul_of_nonneg_left hfast (zero_le_one.trans (Orbit.weight_one _ _))).trans_eq ?_
  change _ = B * Orbit.weight k j * R^j * ‖f‖
  ring

theorem layer_geometric_tail {r : ℝ} (hr : 0 < r) (hr' : r < 1) (k l : ℕ) :
    ∃ V ≥ (0:ℝ), ∀ D J : ℕ, 0 < D → D ≤ J →
      (∑' j : ℕ, Orbit.weight k (j+J) * r^(j+J)) ≤ V / (D:ℝ)^l := by
  let s := Real.sqrt r
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hs' : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hr')
  have hss : s*s = r := Real.mul_self_sqrt hr.le
  let S (k : ℕ) := ∑' j : ℕ, Orbit.weight k j * s^j
  have hS (m : ℕ) : 0 ≤ S m := tsum_nonneg fun j =>
    mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (pow_nonneg hs.le _)
  refine ⟨S k * S l,mul_nonneg (hS k) (hS l),?_⟩
  intro D J hD hDJ
  have h₁ : (∑' j : ℕ, Orbit.weight k (j+J) * r^(j+J)) ≤ S k * s^J := by
    have ha := (summable_nat_add_iff J).mpr (Orbit.weight_sum k hr hr')
    have hb := (summable_nat_add_iff J).mpr (Orbit.weight_sum k hs hs')
    calc
      _ ≤ ∑' j : ℕ, (Orbit.weight k (j+J) * s^(j+J))*s^J := by
        refine ha.tsum_le_tsum (fun j => ?_) (hb.mul_right _)
        rw [← hss,mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hs'.le (by omega))
          (mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (pow_nonneg hs.le _))
      _ = (∑' j : ℕ, Orbit.weight k (j+J) * s^(j+J))*s^J := hb.tsum_mul_right _
      _ ≤ S k * s^J := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs.le _)
        dsimp only [S]
        rw [← (Orbit.weight_sum k hs hs').sum_add_tsum_nat_add J]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
          mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (pow_nonneg hs.le _))
  have h₂ : s^J ≤ S l / (D:ℝ)^l := by
    have hDp : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
    apply (le_div_iff₀ (pow_pos hDp _)).mpr
    have hW : (D:ℝ)^l ≤ Orbit.weight l D := by
      change (D:ℝ)^l ≤ ((D:ℝ)+1)^l
      exact pow_le_pow_left₀ hDp.le (le_add_of_nonneg_right zero_le_one) _
    calc
      s^J * (D:ℝ)^l = (D:ℝ)^l * s^J := mul_comm _ _
      _ ≤ Orbit.weight l D * s^D := mul_le_mul hW
        (pow_le_pow_of_le_one hs.le hs'.le hDJ) (pow_nonneg hs.le _)
        (zero_le_one.trans (Orbit.weight_one ..))
      _ ≤ S l := (Orbit.weight_sum l hs hs').le_tsum D fun j _ =>
        mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (pow_nonneg hs.le _)
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (hS k)).trans_eq (by rw [mul_div_assoc]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
