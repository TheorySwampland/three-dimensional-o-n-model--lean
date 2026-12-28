module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Delay.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Drop

/-! At a fixed threshold for the physical charge ratio, a drop
would supply two labels in every sufficiently large periodic volume.
An interior part of the weighted record has arbitrarily large
volumes in which those same labels are absent. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X in_band)
open Scaling.Thermal.Length.Marked (Wide)
open Scaling.Thermal.Length.Marked.Series (ratio)
open NonGaussian.Qualification (amplitude)

variable {l : ℕ} {δ a α H ρ C F : ℝ}

open Scaling.Thermal.Length.Weak (level level_sq)
open Scaling.Thermal.Length
open Scaling.Collision.Fusion (A)
open Critical (slidingConstant)
open Weak.Lower (portion portion_pos)
open StatisticalMechanics.PhaseDiagram.Threshold (Side)

/-- The threshold is chosen before the distance. The price of
producing two labels is allowed to depend on the distance. -/
def LabelsAt (ρ F : ℝ) : Prop :=
  ∀ ξ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
    ∃ K : ℕ → ℝ, (∀ d, 0 < K d) ∧
      ∀ d i j s l b : ℕ, 10 ≤ d → i + d = j → 4 ≤ l → l < L → L * 2^j ≤ s →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^i) →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j) →
      ratio critical j ≤ ε * ratio critical i →
      ∀ᶠ P : Side in atTop, Labels P ξ (K d) s (2^j) l L b

private theorem cover {s j L : ℕ} (hs : 0 < s) (hj : j + L ≤ Nat.log 2 s) :
    L * 2^j ≤ s := by
  calc
    L * 2^j ≤ 2^L * 2^j := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(j+L) := by rw [pow_add,mul_comm]
    _ ≤ 2^(Nat.log 2 s) := Nat.pow_le_pow_right (by decide) hj
    _ ≤ s := Nat.pow_log_le_self 2 hs.ne'

theorem LabelsAt.lower (hp : LabelsAt ρ F) (hl : 4 ≤ l)
    (ha : 0 < a) (hδ : 12*a ≤ δ) (hα : 0 ≤ α) (hH : 0 < H) :
    ∃ ε > (0 : ℝ), ∃ m : ℕ → ℕ, ∀ᶠ s : ℕ in atTop, Record l s δ →
      ∀ d i j : ℕ, 10 ≤ d → i+d=j → m d ≤ i → j+m d ≤ Nat.log 2 s →
        ((Nat.log 2 s - j : ℕ) : ℝ) ≤ a * (Nat.log 2 s : ℝ) →
        Charge.Regular (X betaChi) (1+α) H (2^j) →
        Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^i) →
        Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j) →
        ε * ratio critical i < ratio critical j := by
  obtain ⟨b,hb⟩ := exists_nat_ge (54 * slidingConstant * Weak.Lower.expense)
  let B := max 6 b
  have hB : 6 ≤ B := le_max_left ..
  have hC := hb.trans (Nat.cast_le.mpr (show b ≤ B from le_max_right ..))
  have hh := portion_pos (show 1 ≤ B by omega)
  let ξ := (portion B / 8) / (127:ℝ)^3
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hu : ξ * (127:ℝ)^3 ≤ portion B / 8 := (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨ε,hε,hp⟩ := hp ξ hξ
  obtain ⟨c,hc,T,_,hi⟩ := Remote.inner_of_regular hH
  obtain ⟨L₀,hL₀,he⟩ := Remote.enlargement hc
  obtain ⟨L,⟨K,hK,hk⟩,hL,hl'⟩ :=
    (hp.and ((eventually_ge_atTop L₀).and (eventually_gt_atTop l))).exists
  obtain ⟨D,hD⟩ := gaps_of_delays (by linarith only [ha,hδ] : 0 < δ) hδ
    hl (hL₀.trans hL) hl' hB hC hc (he L hL critical) hξ hu K hK
  refine ⟨ε,hε,fun d => max T (max L (D d)),?_⟩
  filter_upwards [hD] with s hs hr d i j hd hij h₁ h₂ h₃ hj hi' hj'
  have hT := (show T ≤ j by omega).trans (Nat.lt_two_pow_self (n := j)).le
  have inner := hi critical (2^j) hT (Delay.linear_history (by linarith : 1 ≤ 1+α) hH hj)
  have hgap := hs hr d j (by omega) h₃ inner
  refine lt_of_not_ge fun hfail => ?_
  have hlabels := hk d i j s l B hd hij hl hl' (cover hr.pos (by omega)) hi' hj' hfail
  obtain ⟨_,hno,hyes⟩ := (hgap.and_eventually hlabels).exists
  exact hno hyes

private theorem extend {Y : ℕ → ℝ} {p M : ℝ} {r : ℕ}
    (h : Charge.Regular Y p M r) (hy : 0 < Y r) (hm : M ≤ C) :
    Charge.Regular Y p C r := fun t ht htr =>
  (h t ht htr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) hy.le)

theorem wide_of_lower {ε : ℝ} {i j : ℕ} (hε : 0 < ε) (hij : i + 10 ≤ j)
    (hi : Charge.Regular (X betaChi) (1+α) H (2^i))
    (hj : Charge.Regular (X betaChi) (1+α) H (2^j))
    (hi' : Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^i))
    (hj' : Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j))
    (h : ε * ratio critical i ≤ ratio critical j) :
    Wide α ρ (max (max H F) ε⁻¹) critical i j := by
  have hb : betaChi ∈ Set.Ioc 0 betaChi := in_band critical.property
  have hp := Scaling.Thermal.Length.positive hb
  have hf := (Return.Active.band critical).amplitude_pos
  have hA (t : ℕ) : 0 < A (XY.freeState betaChi) (2^t) := div_pos (hp _) (by positivity)
  have h₁ : H ≤ max (max H F) ε⁻¹ := (le_max_left ..).trans (le_max_left ..)
  have h₂ : F ≤ max (max H F) ε⁻¹ := (le_max_right ..).trans (le_max_left ..)
  refine ⟨hij,extend hi (hp _) h₁,extend hj (hp _) h₁,
    extend hi' (hf _) h₂,extend hj' (hf _) h₂,?_⟩
  change ε * (amplitude (XY.freeState betaChi) (2^i) / level betaChi (2^i)^2) ≤
    amplitude (XY.freeState betaChi) (2^j) / level betaChi (2^j)^2 at h
  rw [level_sq hb,level_sq hb] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ ε⁻¹)
    (mul_pos (hA i) (hf (2^j))).le)
  rw [le_inv_mul_iff₀ hε]
  change ε * (amplitude (XY.freeState betaChi) (2^i) / A (XY.freeState betaChi) (2^i)) ≤
    amplitude (XY.freeState betaChi) (2^j) / A (XY.freeState betaChi) (2^j) at h
  rw [← mul_div_assoc,div_le_div_iff₀ (hA i) (hA j)] at h
  change ε * (A (XY.freeState betaChi) (2^j) * amplitude (XY.freeState betaChi) (2^i)) ≤
    A (XY.freeState betaChi) (2^i) * amplitude (XY.freeState betaChi) (2^j)
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
