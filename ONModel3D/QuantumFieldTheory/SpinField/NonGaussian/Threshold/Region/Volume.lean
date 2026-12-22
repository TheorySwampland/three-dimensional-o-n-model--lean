module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.Translation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A translated cube of radius ⌊θ n⌋ lies in each of the two windows.
Its size gives the fixed volume fractions in embedding/association/peak.md
for the cone estimate and for the two independently averaged outer ends. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {θ : ℝ}

private theorem translated_box (hθ : 0 < θ) (a : ℝ) (n : ℕ) :
    ∃ S : Finset Site, θ^3 * (n : ℝ)^3 ≤ (S.card : ℝ) ∧ ∀ x ∈ S,
      a * n - 1 - θ * n ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) ≤ a * n + θ * n ∧
        ‖x - Pi.single 0 (x 0)‖ ≤ θ * n := by
  let r := ⌊θ * n⌋₊
  let z : Site := Pi.single 0 ⌊a * n⌋
  have ht : 0 ≤ θ * (n : ℝ) := by positivity
  refine ⟨move z (box r),?_,?_⟩
  · rw [move,Finset.card_map,Pressure.box_card,← mul_pow]
    push_cast
    apply pow_le_pow_left₀ ht
    have h : θ * n < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h,Nat.cast_nonneg (α := ℝ) r]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change a * n - 1 - θ * n ≤ ((z + y) 0 : ℝ) ∧ ((z + y) 0 : ℝ) ≤ a * n + θ * n ∧
      ‖z + y - Pi.single 0 ((z + y) 0)‖ ≤ θ * n
    have hn : ‖y‖ ≤ θ * n := (Critical.mem_box_norm.mp hy).trans (Nat.floor_le ht)
    have h0 := (norm_le_pi_norm y 0).trans hn
    rw [Int.norm_eq_abs,abs_le] at h0
    have he : ((z + y) 0 : ℝ) = (⌊a * n⌋ : ℝ) + y 0 := by
      rw [Pi.add_apply,Int.cast_add]
      simp only [z,Pi.single_eq_same]
    refine ⟨?_,?_,?_⟩
    · linarith only [he,h0.1,Int.lt_floor_add_one (a * n)]
    · linarith only [he,h0.2,Int.floor_le (a * n)]
    · apply (pi_norm_le_iff_of_nonneg ht).mpr
      intro i
      by_cases hi : i = 0
      · simpa [hi] using ht
      · simpa [z,hi] using (norm_le_pi_norm y i).trans hn

/-- A fixed positive fraction of the inner volume lies in the cone. -/
theorem cone_volume (hθ : 0 < θ) (hsmall : θ ≤ 1 / 100) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℕ in atTop, ∃ S : Finset Site,
      c * (u : ℝ)^3 ≤ (S.card : ℝ) ∧ ∀ z ∈ S, InCone θ u z := by
  refine ⟨θ^3,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 150] with u hu
  obtain ⟨S,hS,h⟩ := translated_box hθ (11 / 60) u
  refine ⟨S,hS,fun z hz => ?_⟩
  obtain ⟨hl,hr,ht⟩ := h z hz
  have hs := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) u)
  have hu' : (150 : ℝ) ≤ u := by exact_mod_cast hu
  exact ⟨by linarith only [hl,hs,hu'],by linarith only [hr,hs,hu'],ht⟩

/-- Both outer ends may be sampled from the same positive-volume window. -/
theorem outer_volume (hθ : 0 < θ) (hsmall : θ ≤ 1 / 100) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ v : ℕ in atTop, ∃ S : Finset Site,
      c * (v : ℝ)^3 ≤ (S.card : ℝ) ∧ ∀ x ∈ S, InOuter θ v x := by
  refine ⟨θ^3,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 5] with v hv
  obtain ⟨S,hS,h⟩ := translated_box hθ (5 / 4) v
  refine ⟨S,hS,fun x hx => ?_⟩
  obtain ⟨hl,hr,ht⟩ := h x hx
  have hs := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) v)
  have hv' : (5 : ℝ) ≤ v := by exact_mod_cast hv
  exact ⟨by linarith only [hl,hs,hv'],by linarith only [hr,hs,hv'],ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region
