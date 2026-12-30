module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Chain
import Mathlib.Tactic.Linarith

/-! A quarter contraction of the squared gap gives a summable
allowance for discrepancies at consecutive restart depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet.Restart
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ} (h : Tag.Fits ν ε f R e d)
    (ψ : RealTest) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits))

def Adjacent (F : Filter ℕ) : Prop :=
  ∀ n i, ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
    (∫ σ, distance (row h ψ freq g m z D L (n+1))
      (row h ψ freq g m z D (combine m L) n) i σ ∂ν.toMeasure) ≤ Tagged.allowance n + η

theorem of_step {F : Filter ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ n, ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
      gap h ψ freq g m z D (n+1) L ≤ gap h ψ freq g m z D n L/4 + η) :
    Adjacent h ψ freq g m z D F := by
  have he (n : ℕ) : ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
      gap h ψ freq g m z D n L ≤ Tagged.allowance n ^ 2 + η := by
    induction n with
    | zero =>
      intro η hη
      refine Eventually.of_forall fun L => ?_
      let P := longer h ψ freq g m z D 0 L
      let Q := shorter h ψ freq g m z D 0 L
      have hb := ((P.distance_test Q 0).mul (P.distance_test Q 0)).mean ν.toMeasure
      have hu : gap h ψ freq g m z D 0 L ≤ 4 :=
        (le_abs_self _).trans (by simpa only [gap,sq,show (2:ℝ)*2 = 4 by norm_num] using hb)
      exact hu.trans (by rw [Tagged.allowance,pow_zero]; linarith)
    | succ n ih =>
      intro η hη
      filter_upwards [hs n (η/2) (half_pos hη),ih η hη] with L hL hL'
      rw [Tagged.allowance_next]
      linarith only [hL,hL',hη]
  intro n i η hη
  have hn : 0 ≤ Tagged.allowance n := by unfold Tagged.allowance; positivity
  filter_upwards [he n (η^2) (by positivity)] with L hL
  exact le_of_sq_le_sq ((mean_gap h ψ freq g m z D n L hν i).trans
    (hL.trans (by nlinarith))) (by positivity)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
end
