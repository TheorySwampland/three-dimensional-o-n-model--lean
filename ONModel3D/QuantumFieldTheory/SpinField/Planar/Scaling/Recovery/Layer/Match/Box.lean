module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The odd cell width supplies a strict gap between the two updates.
Summing the three pair estimates gives a single cost on the normalized
coarse reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Prediction (gap gap_cast)
open Stress.Fixed.Construction.Mesh.Root.Block (width center center_dist)
local notation "Ω" => SpinConfiguration 2

variable {l b m q t k : ℕ} {M C P K α W : ℝ} {ν π : State} {o i j : Site}
    {F : Site → Fin 2 → Ω → ℝ} {w : Site → ℝ}

theorem center_gap (o : Site) (l : ℕ) (i j : Site) :
    gap (center o l i) (center o l j) = width l * gap i j := by
  apply Nat.cast_injective (R := ℝ)
  rw [gap_cast,Nat.cast_mul,gap_cast,center_dist,dist_eq_norm]

theorem gap_enough (o : Site) (l : ℕ) (ht : 2 ≤ t) (h : t ≤ gap i j) :
    2*(t*l)+1 < gap (center o l i) (center o l j) := by
  rw [center_gap]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ h)
  unfold width
  nlinarith

def coefficient (M C P K : ℝ) (q : ℕ) :=
  M * C^2 * (q:ℝ)^2 + 4 * nearCost M C P K

def total (α W M C P K : ℝ) (b q t : ℕ) :=
  W^2 * (26 * coefficient M C P K q * ((1+(t:ℝ))/b) + farCost M C P * saving α b t)

theorem coefficient_nonneg (hM : 0 ≤ M) (hP : 0 ≤ P) : 0 ≤ coefficient M C P K q := by
  unfold coefficient nearCost
  positivity

private theorem lower_part (hM : 0 ≤ M) (hP : 0 ≤ P) (hk : k < q) :
    M*C^2*(b:ℝ)^2 ≤ coefficient M C P K q * (b:ℝ)^2 / (1+(k:ℝ))^2 := by
  have hh : 1+(k:ℝ) ≤ q := by rw [add_comm]; exact_mod_cast hk
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
    (by positivity : 0 ≤ M*C^2)).trans (le_add_of_nonneg_right (by unfold nearCost; positivity))

private theorem upper_part (hM : 0 ≤ M) (hP : 0 ≤ P) (hk : 1 ≤ k) :
    nearCost M C P K * ((b:ℝ)/k)^2 ≤
      coefficient M C P K q * (b:ℝ)^2 / (1+(k:ℝ))^2 := by
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hn : 0 ≤ nearCost M C P K := by unfold nearCost; positivity
  have he : (1+(k:ℝ))^2 ≤ 4*(k:ℝ)^2 := by
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (α := ℝ) k)]
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ nearCost M C P K * (b:ℝ)^2)).trans ?_
  rw [show nearCost M C P K * (b:ℝ)^2 * (4 * (k:ℝ)^2) =
    4 * nearCost M C P K * (b:ℝ)^2 * (k:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)) (sq_nonneg _)

theorem block_sum (a : Growth ν α C) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hl : 1 ≤ l) (hq : 2 ≤ q) (ht : q ≤ t) (hb : t ≤ width m)
    (hc : ∀ i ∈ box m, Cell ν π (center o l i) l (width m) q t M P K (F i))
    (hw : ∀ i ∈ box m, |w i| ≤ W/(width m:ℝ)^3) (j : Fin 2) :
    (∫ σ, blend (box m) w (fun i => F i j) σ ^ 2 ∂π.toMeasure) ≤
      total α W M C P K (width m) q t := by
  have hw' : (width m:ℝ) = 2*(m:ℝ)+1 := by simp [width]
  have hp : 0 ≤ farCost M C P * saving α (width m) t := by
    unfold farCost saving
    positivity
  unfold total
  rw [hw']
  apply normalized (d := t) (by simpa only [hw'] using hw)
    (fun i hi => (hc i hi).test.continuous j) (coefficient_nonneg hM hP) hp
  · intro i hi u hu h
    rw [← hw']
    rcases lt_or_ge (gap i u) q with hk | hk
    · exact ((hc i hi).raw_pair (hc u hu) a hM hl (by omega) ht j).trans (lower_part hM hP hk)
    exact ((hc i hi).near_pair (hc u hu) a hM hP hl (by omega) hk h hb
      (gap_enough o l (hq.trans hk) le_rfl) j).trans (upper_part hM hP (by omega))
  · intro i hi u hu h
    exact (hc i hi).far_pair (hc u hu) a hM hP hl (by omega) ht hb
      (gap_enough o l (hq.trans ht) h.le) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
