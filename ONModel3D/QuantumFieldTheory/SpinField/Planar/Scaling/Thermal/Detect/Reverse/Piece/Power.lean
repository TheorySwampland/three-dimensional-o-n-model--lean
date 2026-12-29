module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The price of one edge piece has a power gain, with one constant for
all couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Piece
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open StatisticalMechanics.LayerBridge LayerBridge.Twist

private theorem exp_small {P x : ℝ} (hp : 0 ≤ P) (hx : 0 ≤ x) (hu : x ≤ 1) :
    Real.exp (P * x) ≤ 1 + P * Real.exp P * x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(P * x)))
    (Real.exp_pos (P * x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hp hu)) (mul_nonneg hp hx)]

private theorem radius {g m J : ℕ} {B : ℝ}
    (hb : 64 * 22 * B ≤ J) (hg : 128 ≤ g) (hm : J * m ≤ g) :
    1 ≤ g / 32 ∧ (1 / 32 : ℝ) * g ≤ 2 * (↑(g / 32 : ℕ) : ℝ) ∧
    (↑(g / 32 : ℕ) : ℝ) ≤ g / 32 ∧ B * (↑(22 * m : ℕ) : ℝ) ≤ (↑(g / 32 : ℕ) : ℝ) := by
  have h₁ : (g : ℝ) ≤ 64 * (↑(g / 32 : ℕ) : ℝ) :=
    by exact_mod_cast (show g ≤ 64 * (g / 32) by omega)
  have h₂ : (↑(g / 32 : ℕ) : ℝ) * 32 ≤ g := by exact_mod_cast (Nat.div_mul_le_self g 32)
  have h₃ : (J : ℝ) * m ≤ g := by exact_mod_cast hm
  refine ⟨by omega, by linarith only [h₁], by linarith only [h₂], ?_⟩
  push_cast
  linarith only [h₁, h₃, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) m)]

private def coefficient (A ε : ℝ) :=
  88 * A ^ 2 * (8 : ℕ) / (1 / 32 : ℝ) * (44 / (1 / 32 : ℝ)) ^ (2 * ε)

theorem patch_price (ht : Current.BoundedTwist) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 < C ∧ ∃ J : ℕ, 128 ≤ J ∧
      ∀ {r k g m : ℕ} {D K : Finset LatticeBond} (w : Window r k g m D K),
        J ≤ m → J * m ≤ g →
        Price K (w.S ∪ w.A) (1 + C * ((m : ℝ) / g) ^ ζ) := by
  obtain ⟨σ, A, B, hσ, hA, _, hc, _⟩ := Thin.power ht
  let ε := σ - 1 / 2
  have hε : 0 < ε := sub_pos.mpr hσ
  let P := coefficient A ε
  have hP : 0 < P := by unfold P coefficient; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 128 (64 * 22 * B))
  have hj : 128 ≤ J := by exact_mod_cast (le_max_left _ _).trans hJ.le
  have hb := (le_max_right _ _).trans hJ.le
  refine ⟨2 * ε, P * Real.exp P, by positivity, by positivity, J, hj, ?_⟩
  intro r k g m D K w hm hmg β _ Ω o G E h hG he a

  have hm' : m ≤ g := (Nat.le_mul_of_pos_left m (show 0 < J by omega)).trans hmg
  have hg' : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  obtain ⟨hR, hr, hu, hl⟩ := radius hb (show 128 ≤ g by omega) hmg
  have hsep (x) (hx : x ∈ w.U) (y) (hy : y ∈ w.S ∪ w.A) :
      (↑(g / 32 : ℕ) : ℝ) ≤ ‖x - y‖ :=
    hu.trans (w.gap_patch _ hx _ hy)
  have hpow (z : Site) (T : Finset Site) (hx : ∀ x ∈ T, ‖x - z‖ ≤ (↑(22 * m : ℕ) : ℝ))
      (hy : ∀ y ∈ w.S ∪ w.A, (↑(g / 32 : ℕ) : ℝ) ≤ ‖y - z‖) :
      Angle.UniformCross Ω T (w.S ∪ w.A)
        (A * ((↑(22 * m : ℕ) : ℝ) / (↑(g / 32 : ℕ) : ℝ)) ^ (1 / 2 + ε)) := by
    rw [show 1 / 2 + ε = σ by unfold ε; ring]
    exact hc _ _ (by omega) hl z _ _ _ hx hy
  have h₁ := Detect.Tube.marginal_upper_power (β := β) o h hG (fun e hh => w.patch e (he hh))
    (by norm_num : 0 < (1 / 32 : ℝ)) hε (div_pos (Nat.cast_pos.mpr (show 0 < m by omega)) hg')
    (show 1 ≤ m by omega)
    (div_mul_cancel₀ _ hg'.ne').ge hR hr w.count w.cover hsep hA.le hpow a
  have hx : ((m : ℝ) / g) ^ (2 * ε) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hg').mpr (by exact_mod_cast hm')) (by positivity)
  exact h₁.trans (mul_le_mul_of_nonneg_right (exp_small hP.le (by positivity) hx)
    (marginal_pos _ (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece
end
