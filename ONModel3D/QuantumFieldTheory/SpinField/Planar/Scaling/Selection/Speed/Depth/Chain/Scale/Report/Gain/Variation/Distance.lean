module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control a strong distance by actual finite posterior responses.
The exponent of the enclosing cube is fixed before the two input
laws, and the number of steps may depend on the local scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open Reference Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (cubes record positive project)
open Meet.Clipping (direct)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A}
    {d M κ : ℝ} {k J a n t s N N₀ : ℕ}

open Real

/-- A response bound is tested on a single normalized column,
with an arbitrary larger cube in the allowed logarithmic range. -/
def Tested (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (p : ℕ → Letters A) (k N₀ b t : ℕ) (d C₀ U : ℝ) : Prop :=
  ∀ N : ℕ, ∀ f : (↥(box N) → A) → ℝ,
    mixtureMoment (record (p 0) (q 0) (box N)) (conjExponent (k:ℝ)) f ≤ 1 →
    (∀ x, |f x| ≤ d ^ (-(N₀:ℝ))) →
    ∃ s : ℕ, ∃ h : N ≤ s, (s:ℝ) ≤ C₀ * (1 + (N:ℝ) + (1 - log d)) ∧
      |read hc hκ hq h t p f| ≤ (1 + (N:ℝ))^b * U

theorem distance_control (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (J a : ℕ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C > (0:ℝ), ∃ b : ℕ, ∀ {p q : ℕ → Letters A}
      (_ : ∀ j, Lower (p j) κ) (hq : ∀ j, Lower (q j) κ)
      {k N₀ m t : ℕ} {d U : ℝ},
      2 ≤ k → k ≤ J → N₀ + 2 ≤ 2*J → 3 ≤ (N₀:ℝ) * (conjExponent (k:ℝ) - 1) →
      0 < d → d ≤ 1 → 0 ≤ U → (t:ℝ) ≤ C₀ * (1 - log d) →
      (∀ j < t, K.push (p j) = p (j+1) ∧ K.push (q j) = q (j+1)) →
      (∀ j < t, distance (2*J) a (p j) (q j) ≤ d) →
      Tested hc hκ hq p k N₀ m t d C₀ U →
      distance k (max b m) (p 0) (q 0) ≤ U + C * d ^ (7/4:ℝ) := by
  obtain ⟨C,hC,b,hcost⟩ := window_cost κ J a r hC₀
  refine ⟨C+1,by positivity,b,?_⟩
  intro p q hp hq k N₀ m t d U hk hJ hN hN' hd hd' hU ht hs ha htest
  have hr : (k:ℝ).HolderConjugate (conjExponent (k:ℝ)) :=
    HolderConjugate.conjExponent (by exact_mod_cast (show 1 < k from hk))
  have hpow : d^3 ≤ d^(7/4:ℝ) := by
    rw [← Real.rpow_ofNat d 3]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num)
  let v := U + C * d ^ (7/4:ℝ)
  have hv : 0 ≤ v := by unfold v; positivity
  have hfinal : v + d^3 ≤ U + (C+1) * d^(7/4:ℝ) := by
    unfold v
    linarith only [hpow]
  refine (distance_of_clipped_dual hk (max b m) (p 0) (q 0) hd hd' hN' ?_).trans hfinal
  intro N f hf hb
  obtain ⟨s,h,hsize,hrd⟩ := htest N f hf hb
  have he := (read_bound hc hκ hp hq h hs hr hJ hd ha hf hb).trans
    (hcost N₀ N s hN (Nat.cast_nonneg _) hd hd' hsize ht)
  let w := 1 + (N:ℝ)
  have hw : 1 ≤ w := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hm : w^m * U ≤ w^(max b m) * U :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw (le_max_right _ _)) hU
  have hbk : C * w^b * d^(7/4:ℝ) ≤ C * w^(max b m) * d^(7/4:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hw (le_max_left _ _)) hC.le) (by positivity)
  have h₀ : 0 ≤ w := zero_le_one.trans hw
  calc
    _ ≤ |direct (record (p 0) (q 0) (box N)) f - read hc hκ hq h t p f| +
        |read hc hκ hq h t p f| := by
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      rw [sub_add_cancel]
    _ ≤ C * w^(max b m) * d^(7/4:ℝ) + w^(max b m) * U :=
      add_le_add (he.trans hbk) (hrd.trans hm)
    _ = w^(max b m) * v := by unfold v; ring
    _ ≤ 2 * w^(max b m) * v := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (pow_nonneg h₀ _) one_le_two) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
