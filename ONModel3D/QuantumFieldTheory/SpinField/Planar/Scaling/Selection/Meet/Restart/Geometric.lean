module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Quarter
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass one step at a time to the limit in the common angular
sample. No uniform control of the remainders in the depth is
required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open MeasureTheory Filter Critical NonGaussian
open Recovery.Letter Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d Δ : ℝ} (h : Tag.Fits ν ε f R e d)
    (F : Filter ℕ) (ψ : RealTest) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)

def allowance (n : ℕ) : ℝ := 2 * (1/2:ℝ)^n

theorem summable_allowance : Summable allowance :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _

theorem allowance_next (n : ℕ) : allowance (n+1)^2 = allowance n ^ 2 / 4 := by
  rw [allowance,allowance,pow_succ]
  ring

theorem geometric (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ n, ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
      gap h ψ freq g m z t (n+1) L ≤ gap h ψ freq g m z t n L/4 + η) :
    Adjacent h F ψ freq g m z t := by
  have he (n : ℕ) : ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
      gap h ψ freq g m z t n L ≤ allowance n ^ 2 + η := by
    induction n with
    | zero =>
      intro η hη
      exact Eventually.of_forall fun L => (gap_le h ψ freq g m z t 0 L).trans
        (by rw [allowance,pow_zero]; linarith)
    | succ n ih =>
      intro η hη
      filter_upwards [hs n (η/2) (half_pos hη),ih η hη] with L hL hL'
      rw [allowance_next]
      linarith only [hL,hL',hη]
  refine ⟨allowance,summable_allowance,fun n i η hη => ?_⟩
  have hn : 0 ≤ allowance n := by unfold allowance; positivity
  filter_upwards [he n (η^2) (by positivity)] with L hL
  exact le_of_sq_le_sq ((mean_gap h ψ freq g m z t n L hν i).trans
    (hL.trans (by nlinarith))) (by positivity)

variable {t}

theorem adjacent (hν : IsFreeBoundaryState betaChi ν) (hΔ : Δ < 3/4) (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      (∀ n, ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
        idealLoss h ψ freq g m z t n L ≤ gap h ψ freq g m z t n L/16 + η) →
      Adjacent h F ψ freq g m z t := by
  filter_upwards [quarter h ψ freq g hν hΔ ht] with k hk y hi
  apply geometric h F ψ freq g k y t hν
  intro n η hη
  filter_upwards [hi n (η/2) (half_pos hη)] with L hL
  have hb := hk n L (η/2) hL
  rw [show 2*(η/2) = η by ring] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
