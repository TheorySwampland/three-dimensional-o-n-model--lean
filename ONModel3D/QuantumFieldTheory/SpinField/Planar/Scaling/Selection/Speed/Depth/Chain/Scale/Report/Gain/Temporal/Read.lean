module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Distance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the endpoint remainder with the summed covariance term of a finite test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Finset Reference
open Meet.Clipping (direct)
open Meet.Reading (record positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A} {κ : ℝ}

def total (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (h : N ≤ s) (t : ℕ) (p : ℕ → Letters A) (f : Word A N → ℝ) : ℝ :=
  ∑ j ∈ range t, Variation.variation (p j) (positive (hq j) hκ)
    (Critical.Cut.box_subset (Tree.le_combine s r)) (Meet.Terminal.support hc s)
    (Spatial.clipped hc hκ hq h f j)

theorem read_eq (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (h : N ≤ s) (t : ℕ) (p : ℕ → Letters A) (f : Word A N → ℝ) :
    Variation.read hc hκ hq h t p f =
      direct (record (p t) (q t) (box s)) (Spatial.clipped hc hκ hq h f t) +
        total hc hκ hq h t p f := rfl

theorem tested (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (J a b : ℕ)
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C > (0 : ℝ), ∃ b' : ℕ, ∀ {p q : ℕ → Letters A} (hq : ∀ j, Lower (q j) κ)
      {k N₀ t : ℕ} {d U : ℝ},
      0 < t → (t : ℝ) ≤ C₀ * (1 - Real.log d) → N₀ + 2 ≤ 2 * J → 0 < d → d ≤ 1 →
      (∀ N : ℕ, ∀ f : Word A N → ℝ,
        mixtureMoment (record (p 0) (q 0) (box N)) (Real.conjExponent (k : ℝ)) f ≤ 1 →
        (∀ x, |f x| ≤ d ^ (-(N₀ : ℝ))) →
        ∃ s : ℕ, ∃ h : N ≤ s, (s : ℝ) ≤ C₀ * (1 + (N : ℝ) + (1 - Real.log d)) ∧
          |direct (record (p t) (q t) (box s)) (Spatial.clipped hc hκ hq h f t)| ≤
            4 * ((1 + (N : ℝ)) ^ 2 * d ^ 2) + Variation.cost κ J a N₀ s d ∧
          |total hc hκ hq h t p f| ≤ (1 + (N : ℝ)) ^ b * U) →
      Variation.Tested hc hκ hq p k N₀ b' t d C₀ (U + C * d ^ (7 / 4 : ℝ)) := by
  obtain ⟨C, hC, b₀, hcost⟩ := Variation.window_cost κ J a 0 hC₀
  let b' := max 2 (max b b₀)
  refine ⟨4 + C, by positivity, b', ?_⟩
  intro p q hq k N₀ t d U ht₀ ht hN hd hd' htest
  unfold Variation.Tested
  intro N f hf hb
  obtain ⟨s, h, hsize, hend, hcov⟩ := htest N f hf hb
  refine ⟨s, h, hsize, ?_⟩
  let w := 1 + (N : ℝ)
  have hw : 1 ≤ w := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have hU : 0 ≤ U := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hcov)
    (pow_pos (zero_lt_one.trans_le hw) _)
  have htime : (1 : ℝ) ≤ C₀ * (1 - Real.log d) :=
    (show (1 : ℝ) ≤ t by exact_mod_cast ht₀).trans ht
  have hcost' := hcost N₀ N s hN zero_le_one hd hd' hsize htime
  have hcombine : Tree.combine s 0 = s := by simp [Tree.combine, width]
  rw [hcombine, one_mul] at hcost'
  have hd₂ : d ^ 2 ≤ d ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_ofNat d 2]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num)
  have hw₂ : w ^ 2 ≤ w ^ b' := pow_le_pow_right₀ hw (le_max_left _ _)
  have hw_b : w ^ b ≤ w ^ b' := pow_le_pow_right₀ hw ((le_max_left _ _).trans (le_max_right _ _))
  have hw_b₀ : w ^ b₀ ≤ w ^ b' := pow_le_pow_right₀ hw ((le_max_right _ _).trans (le_max_right _ _))
  have hterm : 4 * (w ^ 2 * d ^ 2) ≤ 4 * (w ^ b' * d ^ (7 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hw₂ hd₂ (sq_nonneg _) (pow_nonneg hw₀ _)) (by norm_num)
  have htail : Variation.cost κ J a N₀ s d ≤ C * w ^ b' * d ^ (7 / 4 : ℝ) :=
    hcost'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_b₀ hC.le)
      (Real.rpow_nonneg hd.le _))
  rw [read_eq]
  calc
    _ ≤ |direct (record (p t) (q t) (box s)) (Spatial.clipped hc hκ hq h f t)| +
        |total hc hκ hq h t p f| := abs_add_le _ _
    _ ≤ (4 * (w ^ 2 * d ^ 2) + Variation.cost κ J a N₀ s d) + w ^ b * U := add_le_add hend hcov
    _ ≤ (4 * (w ^ b' * d ^ (7 / 4 : ℝ)) + C * w ^ b' * d ^ (7 / 4 : ℝ)) + w ^ b' * U :=
      add_le_add (add_le_add hterm htail) (mul_le_mul_of_nonneg_right hw_b hU)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
end
