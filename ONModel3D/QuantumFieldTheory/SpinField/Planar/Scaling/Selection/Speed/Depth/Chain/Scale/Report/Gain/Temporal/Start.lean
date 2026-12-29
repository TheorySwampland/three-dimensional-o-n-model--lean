module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Shift
import Mathlib.Tactic.Linarith

/-! Every shifted physical starting law has both a genuine sensor at
a sufficiently large mesh and visits for all requested terminal boxes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet (PositiveScale)
open Meet.Restart
open UniqueCFT.Report (Law)

def Realized {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A}
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (q : Letters A) (ε : ℝ) (L₀ T : ℕ) : Prop :=
  (∃ L ≥ L₀, ∃ P : Sensor A 0 L, ∀ m (v : Word A m), P.mass ν v = entries q (box m) v) ∧
  ∀ i < T, ∀ n ≥ 4, Tree.Visits ν q.toMeasure id (Tree.power (Meet.Terminal.rule hc) i) n ε

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J F : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [MeasurableSpace F] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {l : Filter ℕ} {w : ℕ → ℝ}

theorem realized (u : Rule hν hS h hψ freq δ τ g m z t) (hm : 0 < m) (L h₀ L₀ : ℕ)
    (hw : PositiveScale l w) (hr : Reserve l w) (hl : l ≤ atTop)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    {m' : ℕ} (hm' : 0 < m') (D : Detector F X) (p q : ℕ → ℤ → Letters F)
    (B : ℝ) {C : ℝ} (hC : 0 < C) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let v := fun n : ℕ => layers (letters hν S h ψ freq g m z t L) (n + h₀)
    ∀ᶠ s in sample l w m' B, ∀ j : ℤ, (j.natAbs : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
      ∀ T : ℕ, (T : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
      Realized ν (K := K) Tagged.Omit.interior (Variation.shifted v s j 0) ε L₀ T := by
  intro K v
  let W := B + 4 * C * (m' : ℝ) + h₀
  have ht : Tendsto (fun s : Test w B => s.1.1) (sample l w m' B) l :=
    tendsto_comap.comp (first l w m' B)
  have hlarge := ((radius_top hm L).eventually (eventually_ge_atTop L₀)).filter_mono hl
  filter_upwards [ht.eventually (hr.all hw hlarge W), ht.eventually hw.large,
    Variation.sample_window hw hm' D p q B,
    Spatial.shifted_visits u hm L h₀ hw hr hl ha hm' D p q B hC]
    with s hs hw' hwindow hv j hj T hT
  refine ⟨?_,fun i hi => hv j hj i ((Nat.cast_le.mpr hi.le).trans hT)⟩
  let a := move (s.1.2.val + j) (s.1.1 + h₀)
  have hd : Nat.dist s.1.1 a ≤ s.1.2.val.natAbs + j.natAbs + h₀ := by
    unfold a move Nat.dist
    omega
  have hd' : (Nat.dist s.1.1 a : ℝ) ≤ W * Meet.window w s.1.1 := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_add,Nat.cast_add]
    have h₁ := s.1.2.property
    have h₂ := mul_le_mul_of_nonneg_left hwindow hC.le
    have h₃ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) h₀) hw'
    dsimp [W]
    linarith only [hj,h₁,h₂,h₃]
  let P := accepted ν g m z t L
  refine ⟨Chain.radius m L a,hs a hd',masked hν hS h hψ P freq g m z t L a,?_⟩
  intro M v'
  simp only [Variation.shifted,v,Nat.cast_zero,add_zero,layers]
  exact Chain.mass P (T := K) Tagged.Omit.interior (Tagged.tight h freq hψ)
    hS (boxUnit hν) L ν a M v'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
