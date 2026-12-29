module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback.Window

/-! The common temporal interval used for the reverse estimate.
The right-hand law is the physical one. Every lower bound, visit,
and comparison follows from the same measured price window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Filter Real MeasureTheory NonGaussian Reference
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Meet (PositiveScale)
open Variation (shifted)
open scoped Topology

structure Interval {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A}
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (κ ε : ℝ) (L₀ t k a : ℕ) (d : ℝ) (p q : ℕ → Letters A) : Prop where
  left : ∀ i, Lower (p i) κ
  right : ∀ i, Lower (q i) κ
  step : ∀ i < t, K.push (p i) = p (i+1) ∧ K.push (q i) = q (i+1)
  small : ∀ i ≤ t, distance k a (p i) (q i) ≤ d
  initial : Temporal.Realized ν hc (q 0) ε L₀ t
  visits : ∀ i < t, ∀ n ≥ 4, Tree.Visits ν (q i).toMeasure id (Meet.Terminal.rule hc) n ε

open Critical Stress Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {l : Filter ℕ} {w : ℕ → ℝ}


theorem along (u : Rule hν hS h hψ freq δ τ g m z t) (hm : 0 < m) (L h₀ L₀ : ℕ)
    (hw : PositiveScale l w) (hr : Reserve l w) (hl : l ≤ atTop)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    {m' : ℕ} (hm' : 0 < m') (D : Detector (A × Tag.Bits) X)
    {p : ℕ → ℤ → Letters (A × Tag.Bits)} {v : Letters (A × Tag.Bits)}
    {κ C : ℝ} (B : ℝ) (hC : 0 < C) (k a : ℕ) (σ : ℝ) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let q := fun n : ℕ => Report.layers (letters hν S h ψ freq g m z t L) (n + h₀)
    Track l w K v p κ → Track l w K v q κ →
    ∀ᶠ s in sample l w m' B, controls D p q k a σ (2*C) s →
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ C * (1-log (price D p q s)) →
      ∀ T : ℕ, (T:ℝ) ≤ C * (1-log (price D p q s)) →
      Interval ν (K := K) Tagged.Omit.interior κ ε L₀ T k a
        (price D p q s ^ σ) (shifted p s j) (shifted q s j) := by
  intro K q hp hq
  filter_upwards [layers u hm L h₀ L₀ hw hr hl ha hm' D p q B hC,
    Variation.push hp hw hm' D p q B hC,Variation.push hq hw hm' D p q B hC]
    with s hs hp' hq' hc j hj T hT
  obtain ⟨hi,hv⟩ := hs j hj T hT
  have ht (i : ℕ) (hi : i ≤ T) : (i:ℝ) ≤ C * (1-log (price D p q s)) :=
    (Nat.cast_le.mpr hi).trans hT
  exact ⟨fun i => hp.floor s.1.1 (s.1.2.val+j+i),fun i => hq.floor s.1.1 (s.1.2.val+j+i),
    fun i iT => ⟨hp' j hj i (ht i iT.le),hq' j hj i (ht i iT.le)⟩,
    fun i iT => Variation.small hc hj (ht i iT),hi,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
