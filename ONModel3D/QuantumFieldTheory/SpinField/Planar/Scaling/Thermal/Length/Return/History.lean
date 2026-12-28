module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton

/-! At a pair with no large drop of the harmonic ratio, the two
ordinary records, the outer charge record and the inner charge cost
have common constants. The upper gap and the meeting bound provide
the two complementary history exponents before a strict lower power
is available. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open StatisticalMechanics.PhaseDiagram
open Critical (pointDecayConstant pointDecayConstant_pos)
open Collision.Fusion (Slope A B)
open NonGaussian
open NonGaussian.Long.Range

variable {D c M K : ℝ} {ρ : Slope} {β : Band} {i j : ℕ}

private theorem enlarge {X : ℕ → ℝ} {d C K : ℝ} {R : ℕ}
    (h : Charge.Regular X d K R) (hx : 0 < X R) (hk : K ≤ C) :
    Charge.Regular X d C R :=
  fun r hr hR => (h r hr hR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (by positivity) _)) hx.le)

private theorem ratio (hc : 0 < c) (hd : Density D c) (hw : (2 : ℝ)^j * m β ≤ D)
    (he : logRatio β i ≤ logRatio β j + K) :
    A (XY.freeState β) (2^j) * B (XY.freeState β) (2^i) ≤
      (pointDecayConstant * (2 : ℝ)^K / c) *
        (A (XY.freeState β) (2^i) * B (XY.freeState β) (2^j)) := by
  let ν := XY.freeState β
  have hb := in_band β.property
  have hν : Active ν := Active.band β
  have hj : c * A ν (2^j) ≤ g β j :=
    hd β β.property (2^j) (one_le_pow₀ one_le_two) (by simpa only [Nat.cast_pow, Nat.cast_two] using hw)
  have hi : g β i ≤ pointDecayConstant * A ν (2^i) :=
    Record.Axis.regular_upper hν.regular (one_le_pow₀ one_le_two)
  have ht : relative β i ≤ relative β j * (2 : ℝ)^K := by
    apply (Real.logb_le_logb one_lt_two (relative_pos hb.1 i)
      (mul_pos (relative_pos hb.1 j) (by positivity))).mp
    rw [Real.logb_mul (relative_pos hb.1 j).ne' (by positivity),
      Real.logb_rpow two_pos (by norm_num)]
    exact he
  have ha (k : ℕ) : 0 < A ν (2^k) := hν.A_pos (by positivity)
  have hg (k : ℕ) : 0 < g β k := free_axial_pos hb.1 _
  have hB (k : ℕ) : 0 < B ν (2^k) := hν.amplitude_pos _
  change B ν (2^i) / g β i ≤ B ν (2^j) / g β j * (2:ℝ)^K at ht
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (hg _) (hg _)] at ht
  have h₁ := (mul_le_mul_of_nonneg_left hj (hB i).le).trans
    (ht.trans (mul_le_mul_of_nonneg_left hi (mul_nonneg (hB j).le (by positivity))))
  change A ν (2^j) * B ν (2^i) ≤ _ / c * (A ν (2^i) * B ν (2^j))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  convert h₁ using 1 <;> ring

theorem records (hc : 0 < c) (hd : Density D c) (h : Meeting D)
    (hcomp : Comparison D M) (hg : WindowGap D) :
    ∃ ρ : Slope, 3/2 ≤ ρ.val ∧ ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (β : Band) (i j : ℕ), i + 10 ≤ j → (2 : ℝ)^j * m β ≤ D →
        logRatio β i ≤ logRatio β j + K → Pair D ρ C β i j := by
  obtain ⟨δ,Z,hδ,hZ⟩ := upper_of_gap hg
  let ρ : Slope := ⟨max (3/2) (2-δ), lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by linarith only [hδ])⟩
  have hρ : 3/2 ≤ ρ.val := le_max_left ..
  have hu : Upper D ρ.val Z := by
    intro β hb i j hij hw
    exact (hZ β hb i j hij hw).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sub_nonneg.mpr (Nat.cast_le.mpr hij))) _)
  obtain ⟨Y,hY⟩ := h.three_halves hc hd hcomp
  have hl : Lower D (3-ρ.val) Y := by
    intro β hb i j hij hw
    refine le_trans (sub_le_sub ?_ le_rfl) (hY β hb i j hij hw)
    exact mul_le_mul_of_nonneg_right (by linarith only [hρ]) (sub_nonneg.mpr (Nat.cast_le.mpr hij))
  obtain ⟨F,hF,hreg⟩ := h.amplitude_regular hc hd (by linarith only [hρ]) hu
  refine ⟨ρ,hρ, fun K => ?_⟩
  let E := (2:ℝ) ^ (Y + (3-ρ.val))
  let G := pointDecayConstant * (2 : ℝ)^K / c
  let C := max (max 1 E) (max F (F*G))
  have ho : E ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hb : F ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hr : F * G ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,(le_max_left ..).trans (le_max_left ..),fun β i j hij hw he => ?_⟩
  let ν := XY.freeState β
  have hν : Active ν := Active.band β
  have hi := dyadic_mono (in_band β.property) (show i ≤ j by omega) hw
  have h₀ : 0 ≤ 3 - ρ.val := by linarith only [ρ.property.2]
  have h₁ (k : ℕ) (hk : (2:ℝ)^k * m β ≤ D) :=
    enlarge (hl.regular h₀ β.property hk) (positive (in_band β.property) _) ho
  refine ⟨hij,hw,h₁ i hi,h₁ j hw,enlarge (hreg β β.property j hw) (hν.amplitude_pos _) hb,?_⟩
  have hw' : NearLeg.width ν ρ.val i ≤ F * B ν (2^i) :=
    (dyadicWeight_le_weight ..).trans
      ((regular_iff_weight (by positivity)).mp (hreg β β.property i hi))
  have ha (k : ℕ) : 0 < A ν (2^k) := hν.A_pos (by positivity)
  refine (mul_le_mul_of_nonneg_left hw' (ha j).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (ratio hc hd hw he) hF.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (mul_pos (ha i) (hν.amplitude_pos _)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
