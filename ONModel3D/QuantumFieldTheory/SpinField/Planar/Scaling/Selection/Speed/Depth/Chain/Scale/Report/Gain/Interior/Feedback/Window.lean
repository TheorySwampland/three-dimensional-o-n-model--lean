module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import Mathlib.Tactic.Linarith

/-! The same logarithmic sample has visits at the initial state and at every intermediate layer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet (PositiveScale)
open Meet.Restart
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J F : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [MeasurableSpace F] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {l : Filter ℕ} {w : ℕ → ℝ}

theorem layers (u : Rule hν hS h hψ freq δ τ g m z t) (hm : 0 < m) (L h₀ L₀ : ℕ)
    (hw : PositiveScale l w) (hr : Reserve l w) (hl : l ≤ atTop)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    {m' : ℕ} (hm' : 0 < m') (D : Detector F X) (p q : ℕ → ℤ → Letters F)
    (B : ℝ) {C : ℝ} (hC : 0 < C) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let v := fun n : ℕ => Report.layers (letters hν S h ψ freq g m z t L) (n + h₀)
    ∀ᶠ s in sample l w m' B, ∀ j : ℤ, (j.natAbs : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
      ∀ T : ℕ, (T : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
      Temporal.Realized ν (K := K) Tagged.Omit.interior (Variation.shifted v s j 0) ε L₀ T ∧
      ∀ i < T, ∀ n ≥ 4, Tree.Visits ν (Variation.shifted v s j i).toMeasure id
        (Meet.Terminal.rule (K := K) Tagged.Omit.interior) n ε := by
  intro K v
  filter_upwards [Temporal.realized u hm L h₀ L₀ hw hr hl ha hm' D p q B hC,
    Spatial.shifted_visits u hm L h₀ hw hr hl ha hm' D p q B (mul_pos two_pos hC)]
    with s hs hv j hj T hT
  refine ⟨hs j hj T hT, fun i hi n hn => ?_⟩
  have hi' : (i : ℝ) ≤ C * (1 - Real.log (price D p q s)) :=
    (Nat.cast_le.mpr hi.le).trans hT
  have htriangle : ((j + (i : ℤ)).natAbs : ℝ) ≤ (j.natAbs : ℝ) + (i : ℝ) := by
    exact_mod_cast (Int.natAbs_add_le j (i : ℤ)).trans_eq (by rw [Int.natAbs_natCast])
  have hj' : ((j + (i : ℤ)).natAbs : ℝ) ≤ (2 * C) * (1 - Real.log (price D p q s)) :=
    htriangle.trans (by linarith only [hj, hi'])
  have hz := (Nat.cast_nonneg (α := ℝ) (j + (i : ℤ)).natAbs).trans hj'
  have hvis := hv (j + (i : ℤ)) hj' 0 (by simpa only [Nat.cast_zero] using hz) n hn
  simpa only [Variation.shifted, Nat.cast_zero, add_zero, add_assoc, Tree.power, Tree.extent, v] using hvis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
