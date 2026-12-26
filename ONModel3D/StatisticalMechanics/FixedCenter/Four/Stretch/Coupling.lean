module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch.Value
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Definition

/-! A positive lifted radius increases every incident terminal strength by the common radius ratio up to a factor four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch

open MeasureTheory Four.Stream
open Leaf (Side)
open Spot (level value ends atSide)

variable {N : ℕ+} {V E : Type} (G : Graph N V E)
  {C δ s : ℝ} {x x' : Snapshot N V E} {j : Spot.Site V E} {i : Side E}

theorem active {a a' z t t' : ℝ} (ha : 0 ≤ a') (hz : a' = z * a)
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (ht' : t' ∈ Set.Icc (1/2:ℝ) 2) :
    z * (a * t) / 4 ≤ a' * t' ∧ a' * t' ≤ 4 * z * (a * t) := by
  have h₀ : t ≤ 4 * t' := by linarith only [ht.2, ht'.1]
  have h₁ : t' ≤ 4 * t := by linarith only [ht'.2, ht.1]
  rw [hz] at ha ⊢
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₀ ha, mul_le_mul_of_nonneg_left h₁ ha]

theorem length_le {t t' : ℝ} (hs : 0 < s)
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (ht' : t' ∈ Set.Icc (1/2:ℝ) 2) :
    t / s ≤ 4 * (t' / s) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [ht.2,ht'.1]) hs.le

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem coupling (hs : 0 < s) (h : Spot.Allow C δ) (hp : 0 < level G C j x.1)
    (hr : level G C j x.1 ≤ Spot.size C)
    (he : level G C j x'.1 ^ 2 = (1 - δ) * level G C j x.1 ^ 2 + δ)
    (hv : ∀ l, l ≠ j → value G l x'.1 true = value G l x.1 true)
    (hm : x'.2 = x.2)
    (hT : ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (hT' : ∀ i, G.T x'.1 s x'.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    Crossing.Stretch (ends G j) (level G C j x'.1 / level G C j x.1)
      (fun i => G.amp x.1 true i * G.T x.1 s x.2 true i)
      (fun i => G.T x.1 s x.2 true i / s)
      (fun i => G.amp x'.1 true i * G.T x'.1 s x'.2 true i)
      (fun i => G.T x'.1 s x'.2 true i / s) where
  large := Spot.stretch h hp (Spot.level_nonneg G h.one j x'.1) hr he
  hk _ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  hc _ := div_nonneg (norm_nonneg _) hs.le
  hk' _ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  hc' _ := div_nonneg (norm_nonneg _) hs.le
  on_k i hi := active (norm_nonneg _) (amp_ratio G h.one hp hv hi) (hT i) (hT' i)
  on_c i _ := ⟨length_le hs (hT i) (hT' i), length_le hs (hT' i) (hT i)⟩
  off i hi := by
    obtain ⟨ha, ht⟩ := inactive G hv hm s hi
    simp only [ha, ht, and_self]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch
end
