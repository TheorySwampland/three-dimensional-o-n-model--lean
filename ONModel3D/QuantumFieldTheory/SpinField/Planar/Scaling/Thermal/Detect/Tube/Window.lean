module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Cover
import Mathlib.Tactic.Linarith

/-! A cover by small boxes needs only the cross estimate at their radius,
at every coupling below the critical one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Tube
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

open Angle
open XY.Current (internalBonds)

variable {β : ℝ}

variable {Ω S U Z : Finset Site} {D E : Finset LatticeBond} {w R : ℕ} {C : ℝ}

private def window (U : Finset Site) (w : ℕ) (z : Site) :=
  U.filter fun x => ‖x - z‖ ≤ (11 : ℝ) * w

private theorem window_cover (hw : 1 ≤ w)
    (hcov : ∀ x ∈ U, ∃ z ∈ Z, ‖x - z‖ ≤ (10 : ℝ) * w)
    (e : LatticeBond) (he : e.1 ∈ U ∧ target e ∈ U) :
    ∃ z ∈ Z, e.1 ∈ window U w z ∧ target e ∈ window U w z := by
  obtain ⟨z, hz, h⟩ := hcov _ he.1
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  refine ⟨z, hz, Finset.mem_filter.mpr ⟨he.1, by linarith⟩,
    Finset.mem_filter.mpr ⟨he.2, ?_⟩⟩
  refine (norm_sub_le_norm_sub_add_norm_sub (target e) e.1 z).trans ?_
  rw [target, add_sub_cancel_left, Pi.norm_single, norm_one]
  linarith

private theorem window_bound (hC : 0 ≤ C)
    (h : ∀ (c : Site) (B : Finset Site), (∀ x ∈ B, ‖x - c‖ ≤ (↑(22 * w : ℕ) : ℝ)) →
      (∀ y ∈ S, (R : ℝ) ≤ ‖y - c‖) → UniformCross Ω B S C)
    (hs : ∀ x ∈ U, ∀ y ∈ S, (R : ℝ) ≤ ‖x - y‖) (z : Site) :
    UniformCross Ω (window U w z) S C := by
  by_cases hb : (window U w z).Nonempty
  · obtain ⟨c, hc⟩ := hb
    obtain ⟨hu, hd⟩ := Finset.mem_filter.mp hc
    refine h c _ (fun x hx => ?_) (fun y hy => ?_)
    · have hx' := (Finset.mem_filter.mp hx).2
      refine (norm_sub_le_norm_sub_add_norm_sub x z c).trans ?_
      rw [norm_sub_rev z c]
      push_cast
      linarith
    · rw [norm_sub_rev]
      exact hs _ hu y hy
  · rw [Finset.not_nonempty_iff_eq_empty.mp hb]
    intro t _
    simpa [latticeCross, cross, supported] using hC

/-- A cover on the scale w needs only the cross estimate at radius 22 w. -/
theorem marginal_upper_window [Coupling β] (o : ↥Ω) (h : E ⊆ D) (hD : D ⊆ internalBonds Ω)
    (hU : ∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U) (hw : 1 ≤ w)
    (hcov : ∀ x ∈ U, ∃ z ∈ Z, ‖x - z‖ ≤ (10 : ℝ) * w)
    (hR : 1 ≤ R) (hs : ∀ x ∈ U, ∀ y ∈ S, (R : ℝ) ≤ ‖x - y‖)
    (hC : 0 ≤ C)
    (hc : ∀ (c : Site) (B : Finset Site), (∀ x ∈ B, ‖x - c‖ ≤ (↑(22 * w : ℕ) : ℝ)) →
      (∀ y ∈ S, (R : ℝ) ≤ ‖y - c‖) → UniformCross Ω B S C)
    (a : ↥Ω → Circle) :
    marginal (region Ω S) (Tube.weight β o D) a ≤
      Real.exp (Z.card * (2 * C ^ 2)) * marginal (region Ω S) (Tube.weight β o E) a := by
  refine marginal_upper_cover o h hD Z (window U w)
    (fun e he => window_cover hw hcov e (hU _ he)) ?_
    (fun z _ => window_bound hC hc hs z) a
  intro z _
  apply Finset.disjoint_left.mpr
  intro x hx hxs
  have hh := hs x (Finset.mem_filter.mp hx).1 x hxs
  rw [sub_self, norm_zero] at hh
  exact (not_le.mpr (by exact_mod_cast (show 0 < R from hR) : (0 : ℝ) < R)) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube
end
