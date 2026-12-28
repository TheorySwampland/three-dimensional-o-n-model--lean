module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Unit

/-! A macroscopic fourth-moment gap forces an absolute lower
bound at the measured radius. The small hit boxes are microscopic,
so this step does not require a uniform root constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open Critical Filter Record.Contact StatisticalMechanics.PhaseDiagram
open Newton.Contact (nonneg)
open Packing (density density_pos)

theorem gap_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0:ℝ), ∀ᶠ j in atTop, ∀ b : Band,
      ε ≤ NonGaussian.Charge.gap (XY.freeState b) (2^j) →
      g b j ^ 2 ≤ B * ((2:ℝ)^j)^3 * density b j ^ 4 := by
  obtain ⟨V,d,_,ha,hd,h⟩ := Newton.Small.fixed hε 0
  obtain ⟨C,hC,hu⟩ := unit_mean ha V.A
  let K := max d⁻¹ ((3*((V.C:ℝ)+1))^3)
  have hk : d⁻¹ ≤ K := le_max_left ..
  have hK := (inv_pos.mpr hd).trans_le hk
  refine ⟨K^2*C,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop V.L] with j hj hL b hg
  obtain ⟨N,hn,hN⟩ := ((h b j hL hg).and (hj b)).exists
  have hm : g b j ^ 2 ≤ K * mean (Newton.Contact.nonneg b) j (meeting (N := N) V.C V.a V.A j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (mean_nonneg ..))
    exact (le_inv_mul_iff₀ hd).mpr
      (hn.trans (mean_le _ _ ⟨1,meeting_one V j⟩ (crossing_le V j)))
  have hi : (2:ℝ)^0 ≤ V.a*2^j := by
    rw [pow_zero]
    exact V.room.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hL) ha.le)
  obtain ⟨Z,hZ,hg'⟩ := detect_one (Newton.Contact.nonneg b) (B := 1) le_rfl
    (Nat.zero_le j) hi (le_max_right ..) hm
  rw [pow_zero,div_one] at hZ
  have hs := Finset.sum_le_card_nsmul Z _ _ fun z _ => hN z
  rw [nsmul_eq_mul] at hs
  have he := hs.trans (mul_le_mul_of_nonneg_right hZ (by positivity))
  exact hg'.trans ((mul_le_mul_of_nonneg_left he hK.le).trans_eq (by ring))

private theorem algebra {d B R X : ℝ} (hd : 0 < d) (hB : 0 < B)
    (hr : 0 < R) (hx : 0 < X)
    (hh : (d * (X/R^3))^2 ≤ B * R^3 * (X/R^3)^4) :
    d / Real.sqrt B * R^(3/2:ℝ) ≤ X := by
  refine (sq_le_sq₀ (by positivity) hx.le).mp ?_
  rw [mul_pow,div_pow,Real.sq_sqrt hB.le,← Real.rpow_mul_natCast hr.le,
    show (3/2:ℝ)*(↑(2:ℕ):ℝ) = 3 by norm_num,Real.rpow_ofNat]
  field_simp at hh ⊢
  linarith only [hh]

theorem density_lower (ht : Current.BoundedTwist) {d : ℝ} (hd : 0 < d) :
    ∃ a > (0:ℝ), ∀ᶠ j in atTop, ∀ b : Band, d * density b j ≤ g b j →
      a * ((2:ℝ)^j)^(3/2:ℝ) ≤ X b (2^j) := by
  obtain ⟨ε,hε,hg⟩ := gap_of_axial ht hd
  obtain ⟨B,hB,he⟩ := gap_bound hε
  refine ⟨d/Real.sqrt B,by positivity,?_⟩
  filter_upwards [he,(tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1:ℕ)<2)).eventually_ge_atTop 64] with j hj hr b hp
  have hb := in_band b.property
  have hh := (pow_le_pow_left₀ (mul_pos hd (density_pos hb j)).le hp 2).trans
    (hj b (hg b _ hr hp))
  refine algebra hd hB (by positivity) (positive hb _) ?_
  have hu : density b j = X b (2^j) / ((2:ℝ)^j)^3 := by
    change X b (2^j) / (↑(2^j:ℕ):ℝ)^3 = _
    rw [Nat.cast_pow,Nat.cast_two]
  rwa [hu] at hh

theorem peak_lower (ht : Current.BoundedTwist) :
    ∃ a > (0:ℝ), ∀ᶠ j in atTop, ∀ b : Band, Weak.Peak b j →
      a * ((2:ℝ)^j)^(3/2:ℝ) ≤ X b (2^j) := by
  obtain ⟨d,hd,hl⟩ := Weak.Peak.density
  obtain ⟨a,ha,he⟩ := density_lower ht hd
  refine ⟨a,ha,?_⟩
  filter_upwards [hl,he] with j hj h b hp
  exact h b (hj b (in_band b.property) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
