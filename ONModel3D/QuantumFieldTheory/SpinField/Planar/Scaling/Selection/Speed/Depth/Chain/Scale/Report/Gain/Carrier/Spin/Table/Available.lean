module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import Mathlib.Tactic.Linarith

/-! A reserve of accepted indices gives every comparison interval
from the same running table, at any fixed shift of its index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table

open Critical Filter MeasureTheory NonGaussian Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet (PositiveScale)
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}


theorem available (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D) (hm : 0 < m) (L h₀ : ℕ)
    {l : Filter ℕ} {w : ℕ → ℝ} (hw : PositiveScale l w) (hr : Reserve l w) (hl : l ≤ atTop)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n) :
    Gain.Interior.Available ν (Lookup.interior ψ f g m z D) ε l w
      (fun n => Report.layers (Lookup.letters hν S h ψ freq g m z t D L) (n+h₀)) := by
  intro L₀ W
  have hv := (Table.visits u hm L).filter_mono hl
  have ht := ((radius_top hm L).eventually (eventually_ge_atTop L₀)).filter_mono hl
  filter_upwards [hr.all hw (ha.and (hv.and ht)) (2*W+h₀),hw.large] with n hs hn j hj T hT
  let a := move j (n+h₀)
  have hh (b : ℕ) (hu : a ≤ b) (hv : b ≤ a+T) :
      (Nat.dist n b : ℝ) ≤ (2*W+h₀)*Meet.window w n := by
    have hdist : Nat.dist n b ≤ j.natAbs+h₀+T := by
      unfold a move at hu hv
      unfold Nat.dist
      omega
    refine (Nat.cast_le.mpr hdist).trans ?_
    rw [Nat.cast_add,Nat.cast_add]
    linarith only [hj,hT,le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) h₀) hn]
  have hstart := (hs a (hh a le_rfl (Nat.le_add_right _ _))).2
  let P := accepted ν g m z t L
  refine ⟨⟨Chain.radius m L a,hstart.2,Lookup.masked hν hS h hψ P freq g m z D L a,?_⟩,?_⟩
  · exact Chain.mass P (Lookup.interior ψ f g m z D) (Tagged.tight h freq hψ)
      hS (boxUnit hν) L ν a
  intro i hi
  exact hstart.1 i (fun b hb hb' => (hs b (hh b hb (by omega))).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table
