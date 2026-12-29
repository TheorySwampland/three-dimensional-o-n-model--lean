module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Pairing.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Detector
import Mathlib.Tactic.Abel

/-! The same actual depth is used for both adjacent newly initialized
laws. Compare their detector increment with the live chain increment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical Filter MeasureTheory NonGaussian Reference Asymptotics
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open Meet (PositiveScale)
open Meet.Weight (actual)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} {X : Type*} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

theorem Rule.fresh_read_accuracy (u : Rule hν hS h hψ freq δ τ g m z t)
    {l : Filter ℕ} {w D : ℕ → ℝ} (hw : PositiveScale l w)
    (hc : Common l w D) (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    (T : Detector (A × Tag.Bits) X) (j p : ℕ) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let Y := initial ν S (boxUnit hν) (Tagged.reader h ψ freq) m L
    (fun n => T.read (letters hν S h ψ freq g m z t L (n+j)) -
      T.read (fresh K Y (actual w D n) (n+j))) =O[l] fun n => w n^p := by
  intro K Y
  apply detector_bigO T
  intro N v
  exact u.fresh_accuracy hw hc ha j N v p

theorem Rule.fresh_pairing (u : Rule hν hS h hψ freq δ τ g m z t)
    {l : Filter ℕ} {w D : ℕ → ℝ} (hw : PositiveScale l w)
    (hc : Common l w D) (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    (T : Detector (A × Tag.Bits) X) (p : ℕ) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let Y := initial ν S (boxUnit hν) (Tagged.reader h ψ freq) m L
    let Z := letters hν S h ψ freq g m z t L
    (fun n => (T.read (Z (n+1)) - T.read (Z n)) -
      (T.read (fresh K Y (actual w D n) (n+1)) - T.read (fresh K Y (actual w D n) n)))
      =O[l] fun n => w n^p := by
  intro K Y Z
  have h₁ := u.fresh_read_accuracy hw hc ha T 1 p
  have h₀ := u.fresh_read_accuracy hw hc ha T 0 p
  refine (h₁.sub h₀).congr_left fun n => ?_
  change (T.read (Z (n+1)) - T.read (fresh K Y (actual w D n) (n+1))) -
    (T.read (Z n) - T.read (fresh K Y (actual w D n) n)) = _
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
