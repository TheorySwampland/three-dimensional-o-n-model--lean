module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Thin deletions covered by linearly many small boxes have small cost,
uniformly in the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Tube
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

variable {c δ η : ℝ} {n w R M K : ℕ}

private theorem small_gain (hc : 0 < c) (hδ : 0 < δ) (K : ℕ) :
    ∃ η : ℝ, 0 < η ∧ 88 * η ^ 2 * K ≤ Real.log (1 + δ) * c := by
  have hl := Real.log_pos (show 1 < 1 + δ by linarith)
  let η := Real.sqrt (Real.log (1 + δ) * c / (88 * ((K : ℝ) + 1)))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  refine ⟨η, hη, ?_⟩
  calc
    _ ≤ 88 * η ^ 2 * (K + 1 : ℝ) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by
      unfold η
      rw [Real.sq_sqrt (by positivity)]
      field_simp

private theorem scale_cost (hδ : 0 < δ) (hη : 88 * η ^ 2 * K ≤ Real.log (1 + δ) * c)
    (hR : 1 ≤ R) (hr : c * n / 2 ≤ R) {N : ℕ} (hN : N * w ≤ K * n) :
    Real.exp (N * (2 * (η * Real.sqrt ((↑(22 * w : ℕ) : ℝ) / R)) ^ 2)) ≤ 1 + δ := by
  have hl := Real.log_pos (show 1 < 1 + δ by linarith)
  have hp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R from hR)
  have hN' : (N : ℝ) * w ≤ (K : ℝ) * n := by exact_mod_cast hN
  apply (Real.le_log_iff_exp_le (by positivity : 0 < 1 + δ)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  calc
    _ = 44 * η ^ 2 * (N * (w : ℝ)) / R := by ring
    _ ≤ 44 * η ^ 2 * (K * (n : ℝ)) / R := by gcongr
    _ = (88 * η ^ 2 * K * n / 2) / R := by ring
    _ ≤ (Real.log (1 + δ) * c * n / 2) / R := by gcongr
    _ = Real.log (1 + δ) * (c * n / 2) / R := by ring
    _ ≤ Real.log (1 + δ) :=
      (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hr hl.le)

private theorem radius_bound (hM : 1 ≤ M) (hw : 1 ≤ w)
    (hγ : (w : ℝ) ≤ c / (22 * (M : ℝ)) * n) :
    M * (22 * w) ≤ ⌊c * n⌋₊ ∧ 1 ≤ ⌊c * n⌋₊ ∧ c * n / 2 ≤ (⌊c * n⌋₊ : ℝ) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M from hM)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hγ
  have hr : M * (22 * w) ≤ ⌊c * n⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [hγ]
  have hp : 1 ≤ ⌊c * n⌋₊ := le_trans (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) hr
  have hp' : (1 : ℝ) ≤ ⌊c * n⌋₊ := by exact_mod_cast hp
  exact ⟨hr, hp, by linarith only [hp', Nat.lt_floor_add_one (c * n)]⟩

/-- The comparison for a thin covered set, with one width for all
couplings below the critical one. -/
def ThinDeletion : Prop :=
  ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ γ * n →
      ∀ β : ℝ, Coupling β →
      ∀ (Ω : Finset Site) (o : ↥Ω) (D E : Finset LatticeBond) (U S Z : Finset Site),
        E ⊆ D → D ⊆ XY.Current.internalBonds Ω →
        (∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U) →
        Z.card * w ≤ K * n →
        (∀ x ∈ U, ∃ z ∈ Z, ‖x - z‖ ≤ (10 : ℝ) * w) →
        (∀ x ∈ U, ∀ y ∈ S, c * n ≤ ‖x - y‖) →
        ∀ a : ↥Ω → Circle, marginal (region Ω S) (Tube.weight β o D) a ≤
          (1 + δ) * marginal (region Ω S) (Tube.weight β o E) a

/-- Arbitrary deletions in a linearly covered set are invisible at a
macroscopic distance as the relative width tends to zero. -/
theorem thinDeletion_of_smallCross (h : Thin.SmallCross) : ThinDeletion := by
  intro c hc K δ hδ
  obtain ⟨η, hη, hg⟩ := small_gain hc hδ K
  obtain ⟨M, hM, hcross⟩ := h η hη
  refine ⟨c / (22 * M), by positivity, Eventually.of_forall ?_⟩
  intro n w hw hγ β _ Ω o D E U S Z hE hD hU hN hcov hs a
  obtain ⟨hr, hR, hr'⟩ := radius_bound hM hw hγ
  have hsep (x : Site) (hx : x ∈ U) (y : Site) (hy : y ∈ S) :
      (⌊c * n⌋₊ : ℝ) ≤ ‖x - y‖ :=
    (Nat.floor_le (by positivity : 0 ≤ c * n)).trans (hs x hx y hy)
  have hb := marginal_upper_window (β := β) o hE hD hU hw hcov hR hsep (C :=
    η * Real.sqrt ((↑(22 * w : ℕ) : ℝ) / ⌊c * n⌋₊)) (by positivity)
    (fun z B => hcross _ _ (by omega) hr z Ω B S) a
  exact hb.trans (mul_le_mul_of_nonneg_right (scale_cost hδ hg hR hr' hN)
    (marginal_pos _ (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _).le)

theorem thinDeletion (ht : Current.BoundedTwist) : ThinDeletion :=
  thinDeletion_of_smallCross (Thin.smallCross ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube
end
