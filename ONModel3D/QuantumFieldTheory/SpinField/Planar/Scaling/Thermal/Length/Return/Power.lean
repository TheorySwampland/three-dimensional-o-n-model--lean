module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton

/-! Two powers with one common margin on the actual integer prefix.
The charge-to-spin ratio decreases at least as a positive power and
at most as a power strictly smaller than one. All four estimates
compare values of one free state at the same two radii. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open NonGaussian (betaChi)
open Ratio (value value_pos)

variable {D c : ℝ}

def Return.Powers (D η C : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ r R : ℕ, 1 ≤ r → r ≤ R → (R:ℝ) * m β ≤ D →
    C⁻¹ * ((R:ℝ)/r)^(3/2+η) ≤ X β R / X β r ∧
    X β R / X β r ≤ C * ((R:ℝ)/r)^(2-η) ∧
    C⁻¹ * ((r:ℝ)/R)^(1-2*η) ≤ value β R / value β r ∧
    value β R / value β r ≤ C * ((r:ℝ)/R)^(2*η)

theorem Meeting.powers_of_noPlateau (h : Meeting D) (hc : 0 < c) (hd : Density D c)
    (hg : WindowGap D) (hp : NoPlateau) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 1 ≤ C ∧ Return.Powers D η C := by
  obtain ⟨M,hM,hm⟩ := h.comparison hc hd
  obtain ⟨δ,hδ,he⟩ := hm.decay hM hp
  obtain ⟨ε,B,hε,hu⟩ := upper_of_gap hg
  let η := min (1/4) (min (δ/2) ε)
  have hη : 0 < η := lt_min (by norm_num) (lt_min (half_pos hδ) hε)
  have hη₁ : η ≤ 1/4 := min_le_left ..
  have hη₂ : 2 * η ≤ δ := by
    have : η ≤ δ/2 := (min_le_right _ _).trans (min_le_left ..)
    linarith only [this]
  have hη₃ : η ≤ ε := (min_le_right _ _).trans (min_le_right ..)
  have hq : Upper D (2-η) B := by
    intro β hb i j hij hw
    exact (hu β hb i j hij hw).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hη₃ _)
        (sub_nonneg.mpr (Nat.cast_le.mpr hij))) _)
  have hr : ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ i j : ℕ, i ≤ j →
      (2:ℝ)^j * m β ≤ D → 2*η * ((j:ℝ)-i) - (M+1) ≤ logRatio β i - logRatio β j := by
    intro β hb i j hij hw
    refine le_trans (sub_le_sub ?_ le_rfl) (he β hb i j hij hw)
    exact mul_le_mul_of_nonneg_right hη₂ (sub_nonneg.mpr (Nat.cast_le.mpr hij))
  obtain ⟨A,hl⟩ := h.lower_of_rate hc hd (by positivity) hr
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hl
  obtain ⟨a,ha,b,hb,hx⟩ := transfer (by positivity) (by linarith only [hη₁]) hl hq
  obtain ⟨u,hu,hup⟩ := Ratio.transfer hc hd (by positivity) hr
  obtain ⟨l,hl,hlo⟩ := h.reverse_power hc hd (by linarith only [hη₁]) hq
  rw [show 2*(2-η)-3 = 1-2*η by ring] at hlo
  let C := max 1 (max (max a⁻¹ b) (max l u))
  have hC : 1 ≤ C := le_max_left ..
  have hC₀ := zero_lt_one.trans_le hC
  have h₁ : max a⁻¹ b ≤ C := (le_max_left _ _).trans (le_max_right ..)
  have h₂ : max l u ≤ C := (le_max_right _ _).trans (le_max_right ..)
  refine ⟨η,C,hη,hη₁,hC,fun β hβ r R hr hrR hw => ?_⟩
  have hband := in_band hβ
  have hv := value_pos hband.1 r
  have hvr := value_pos hband.1 R
  have hp := positive hband r
  obtain ⟨h₃,h₄⟩ := hx β hβ r R hr hrR hw
  refine ⟨?_,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans ((le_div_iff₀ hp).mpr h₃)
    exact (inv_le_comm₀ hC₀ ha).mpr ((le_max_left _ _).trans h₁)
  · exact ((div_le_iff₀ hp).mpr h₄).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans h₁) (by positivity))
  · have hr' := Nat.cast_pos (α := ℝ) |>.mpr hr
    have hR' := Nat.cast_pos (α := ℝ) |>.mpr (hr.trans hrR)
    rw [le_div_iff₀ hv, show (r:ℝ)/R = ((R:ℝ)/r)⁻¹ by rw [inv_div],
      Real.inv_rpow (by positivity), ← mul_inv, inv_mul_le_iff₀ (by positivity)]
    exact (hlo β hβ r R hr hrR hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h₂) (by positivity)) hvr.le)
  · exact ((div_le_iff₀ hv).mpr (hup β hβ r R hr hrR hw)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h₂) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
