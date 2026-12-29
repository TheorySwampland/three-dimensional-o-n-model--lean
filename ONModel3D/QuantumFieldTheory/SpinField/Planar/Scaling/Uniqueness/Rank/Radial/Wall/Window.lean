module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Window.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The original signal lies below radius one sixteenth. Its unit
Kelvin image misses the closed ball of sup norm eight. Inversion
transports the same positive density witness and the two disjoint supports. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory
open QFTInfra.Foundation (Point)
open Thermal.Bond.Single Thermal.Infrared Thermal.Infrared.Correlation
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good inv_inv radius_inv)

variable {X : Pulse} {b Δ : ℝ} {f : RealTest}

private theorem band {x : Point 2} (hs : X.supported b) (hb : 0 < b) (hb' : b < 1/8)
    (hx : x ∈ tsupport ⇑X.pair.1 ∨ x ∈ tsupport ⇑X.pair.2) :
    0 < radius x ∧ radius x < 1/16 := by
  have hmem (g : RealTest) (h : ∀ y, radius y ∉ Set.Ioo (b/4) (b/2) → g y = 0) :
      tsupport ⇑g ⊆ {y | radius y ∈ Set.Icc (b/4) (b/2)} := by
    refine closure_minimal ?_ (isClosed_Icc.preimage Collision.radius_continuous)
    intro y hy
    apply Set.Ioo_subset_Icc_self
    by_contra he
    exact hy (h y he)
  have ht : radius x ∈ Set.Icc (b/4) (b/2) := hx.elim
    (fun h => hmem X.pair.1 (fun y hy => (hs y hy).1) h)
    (fun h => hmem X.pair.2 (fun y hy => (hs y hy).2) h)
  exact ⟨by linarith only [ht.1, hb], by linarith only [ht.2, hb']⟩

private theorem positive_image (hf : Good f) {x : Point 2} (hx : 0 < f x) (Δ : ℝ) :
    0 < kelvin Δ f (UniqueCFT.Kelvin.inv x) := by
  have hx' := hf.nonzero (subset_tsupport _ hx.ne')
  rw [kelvin_acts Δ f hf, inv_inv]
  exact mul_pos (Real.rpow_pos_of_pos
    ((radius_inv hx').trans_gt (inv_pos.mpr (Collision.radius_pos hx'))) _) hx

private theorem valid_image (hf : Good f) (hn : ∀ x, 0 ≤ f x) (Δ : ℝ) :
    Collision.Window (kelvin Δ f) := by
  refine ⟨((kelvin_acts Δ).good hf).1, fun x => ?_⟩
  rw [kelvin_acts Δ f hf]
  exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (hn _)

theorem windows (ha : Active X.pair) (hs : X.supported b) (hb : 0 < b) (hb' : b < 1/8)
    (Δ : ℝ) : Windows (inverted Δ X.pair) X.pair := by
  have hz : radius (0 : Point 2) = 0 := by simp [radius]
  have ho : X.pair.1 0 = 0 ∧ X.pair.2 0 = 0 :=
    hs 0 (fun h => by linarith only [hz, h.1, hb])
  have hm : (0 : Point 2) ∉ tsupport ⇑X.pair.1 ∪ tsupport ⇑X.pair.2 := by
    intro h
    have hx := (band hs hb hb' h).1
    exact hx.ne hz.symm
  have h₁ : Good X.pair.1 := ⟨ha.admissible.1.1,fun h => hm (.inl h)⟩
  have h₂ : Good X.pair.2 := ⟨ha.admissible.2.1,fun h => hm (.inr h)⟩
  have ht := kelvin_acts Δ
  refine ⟨⟨⟨valid_image h₁ ha.admissible.1.2 Δ,valid_image h₂ ha.admissible.2.2 Δ⟩,
    (Set.disjoint_image_of_injective UniqueCFT.Kelvin.inv_bijective.1 ha.disjoint).mono
      (ht.support h₁) (ht.support h₂), ?_⟩, ?_, ha, ?_, ho⟩
  · obtain ⟨u,hu⟩ := ha.positive
    have hv : 0 < X.pair.1 (u 0) * X.pair.2 (u 1) := hu
    have hu₁ := pos_of_mul_pos_left hv (ha.admissible.2.2 _)
    have hu₂ := pos_of_mul_pos_right hv (ha.admissible.1.2 _)
    exact ⟨UniqueCFT.Kelvin.inv ∘ u, mul_pos (positive_image h₁ hu₁ Δ) (positive_image h₂ hu₂ Δ)⟩
  · intro x hx
    have ho' : X.pair.1 (UniqueCFT.Kelvin.inv x) = 0 ∧ X.pair.2 (UniqueCFT.Kelvin.inv x) = 0 := by
      by_cases hn : x = 0
      · simpa only [hn, UniqueCFT.Kelvin.inv_zero] using ho
      apply hs
      intro hi'
      have hy : 16 < radius x := by
        have hv : (radius x)⁻¹ < 1/16 := (radius_inv hn).symm.trans_lt
          (hi'.2.trans (by linarith only [hb']))
        exact (inv_lt_inv₀ (Collision.radius_pos hn) (by norm_num : (0:ℝ) < 16)).mp
          (by simpa only [one_div] using hv)
      linarith only [hy,Collision.Ring.radius_le_two_norm x,hx]
    change kelvin Δ X.pair.1 x = 0 ∧ kelvin Δ X.pair.2 x = 0
    simp only [ht _ h₁,ht _ h₂,ho'.1,ho'.2,mul_zero,and_self]
  intro x hx
  apply hs
  intro hn
  linarith only [Collision.norm_le_radius x, hn.2, hb', hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
