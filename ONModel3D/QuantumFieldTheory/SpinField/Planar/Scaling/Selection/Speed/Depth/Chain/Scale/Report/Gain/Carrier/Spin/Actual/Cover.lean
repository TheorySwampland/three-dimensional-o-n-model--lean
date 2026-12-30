module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Stage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Sensor
import Mathlib.Tactic.Linarith

/-! The masked sensors move with the spins, so a window of accepted
levels is a stage as soon as the low functions can be removed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Arranged Invariant)
open Meet.Restart
open UniqueCFT.Report (Law)
open Equator.Window.Prediction (gap)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {A E : Type} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [NormedAddCommGroup E] {q r m L a n N : ℕ}
    {ψ : RealTest} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ τ freq z t κ : ℝ} {g : ↥(box N) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {h : Tag.Fits ν ε f R e d}
    {hψ : Stair.Interior ψ} {φ : Group3 →* Equiv.Perm A}

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem masked_covariant (hφ : Adapted f R φ) (hinv : Invariant ψ) (hg : Arranged g) (P : ℕ → Prop)
    (freq : ℝ) (m : ℕ) (z t : ℝ) (L i : ℕ) :
    Covariant (bits φ) (reader (Chain.masked hν hS h hψ P freq g m z t L i)) := fun u σ j b =>
  Contact.masked_turn hν hS h hψ hφ hinv hg P freq m z t L i u σ j b

/-- One window of accepted levels. -/
theorem stage_window (hm : 1 ≤ m) {s : ℕ} (hs : 2 ≤ s) (hsm : s ≤ m)
    (hmargin : ∀ b i, Mask.coefficient m (Tag.menu ψ f) g b i ≠ 0 → gap 0 i+s ≤ m)
    (u : Chain.Gain.Joint hν hS h hψ freq δ τ g m z t (1/2)) (hφ : Adapted f R φ) (hinv : Invariant ψ)
    (hg : Arranged g) (hacc : ∀ i < n+1, Chain.accepted ν g m z t L (a+i))
    (hrep : ∀ i, Reported ν (letters hν S h ψ freq g m z t L (a+i))
      (Chain.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+i)) κ ε)
    {C η : ℝ} {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E}
    (hlow : ∀ l < n, ∀ x, low l x ∈ Even ν)
    (hrem : ∀ l < n, Removal (Even ν) (mesh m L a l) (m*mesh m L a l) C η (low l) (coef l)) :
    Stage ν m s n (Tagged.Omit.channel ψ f R e freq g m z t) (uniform (A × Tag.Bits)) (bits φ)
      (fun i => Chain.radius m L (a+i))
      (fun i => Chain.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+i))
      (fun i => letters hν S h ψ freq g m z t L (a+i)) κ ε C η low coef
      (fun i => {V | Gain.Tangent (Chain.radius m L (a+i+1)) V}) :=
  stage hm hs hsm hmargin u hφ hinv hg hacc hrep (fun _ => masked_covariant hφ hinv hg _ _ _ _ _ _ _)
    hlow hrem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
