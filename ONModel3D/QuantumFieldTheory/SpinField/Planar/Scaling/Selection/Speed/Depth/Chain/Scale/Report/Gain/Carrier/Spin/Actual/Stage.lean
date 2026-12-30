module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Course
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Expand
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The masked chain of tagged reports on a window of accepted levels is
a stage. The covariance of its sensors and the removal of the low
functions are the only inputs which are not part of the update rule. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Band.Tree (one combine power)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Arranged Invariant)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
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

omit [Nonempty A] in
theorem push_letters {i : ℕ} (hi : Chain.accepted ν g m z t L i) :
    (Tagged.Omit.channel ψ f R e freq g m z t).push (letters hν S h ψ freq g m z t L i) =
      letters hν S h ψ freq g m z t L (i+1) := (ite_eq_left hi).symm

/-- All hypotheses on one window of the actual chain. -/
theorem stage (hm : 1 ≤ m) {s : ℕ} (hs : 2 ≤ s) (hsm : s ≤ m)
    (hmargin : ∀ b i, Mask.coefficient m (Tag.menu ψ f) g b i ≠ 0 → gap 0 i+s ≤ m)
    (u : Chain.Gain.Joint hν hS h hψ freq δ τ g m z t (1/2)) (hφ : Adapted f R φ) (hinv : Invariant ψ)
    (hg : Arranged g) (hacc : ∀ i < n+1, Chain.accepted ν g m z t L (a+i))
    (hrep : ∀ i, Reported ν (letters hν S h ψ freq g m z t L (a+i))
      (Chain.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+i)) κ ε)
    (hcov : ∀ i, Covariant (bits φ) (reader
      (Chain.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+i))))
    {C η : ℝ} {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E}
    (hlow : ∀ l < n, ∀ x, low l x ∈ Even ν)
    (hrem : ∀ l < n, Removal (Even ν) (mesh m L a l) (m*mesh m L a l) C η (low l) (coef l)) :
    Stage ν m s n (Tagged.Omit.channel ψ f R e freq g m z t) (uniform (A × Tag.Bits)) (bits φ)
      (fun i => Chain.radius m L (a+i))
      (fun i => Chain.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+i))
      (fun i => letters hν S h ψ freq g m z t L (a+i)) κ ε C η low coef
      (fun i => {V | Gain.Tangent (Chain.radius m L (a+i+1)) V}) where
  interior := Tagged.Omit.interior
  one_le := by omega
  le := hsm
  grow _ := rfl
  rule i hi σ := by
    have h₁ : Chain.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+i+1) =
        (one (Chain.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+i)) m
          (Terminal.rule Tagged.Omit.interior)).output := ite_eq_left (hacc i hi)
    exact congrArg (fun P : Sensor (A × Tag.Bits) 0 _ => P.read σ) h₁
  central := by
    rw [Tagged.Omit.rule]
    exact central_mask hmargin
  natural := natural_omit hφ hinv hg e freq m z t Tagged.Omit.interior
  covariant := hcov
  continuous i := Gain.masked_continuous hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+i)
  reported := hrep
  homogeneous i := Carrier.homogeneous hν hS h hψ freq g m z t L (a+i)
  push i hi := push_letters (hacc i hi)
  member _ V hc hs hz hv := ⟨hc,hs,hz,colored_of_covariant hv⟩
  course := course hm hs hsm hmargin (fun l hl => hacc l (Nat.lt_succ_of_le hl))
    (fun l _ => u.rule.admissible (fun _ hi => hi) (a+l+1)) (fun l hl => hacc (l+1) (by omega))
    u.signed (fun _ _ _ => rfl) hlow hrem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
