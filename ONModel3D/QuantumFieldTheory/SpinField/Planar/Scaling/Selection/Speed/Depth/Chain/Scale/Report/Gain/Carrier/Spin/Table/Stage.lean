module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Course
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Run
import Mathlib.Tactic.Linarith

/-! Any accepted window of the running harmonic table realizes
one stage for expansion and the removal of hidden states. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table

open Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Equator.Window.Prediction (gap)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

private theorem stationary {ν : ProbabilityMeasure Ω} {A : Type} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {l : ℕ} {p : Letters A}
    {P : Sensor A 0 l} {κ δ : ℝ} (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ) :
    Homogeneous p := by
  rw [← h.draw]
  let τ (i : Site) := StatisticalMechanics.shift (N := 2) (Block.center 0 l i)
  refine (reader P).homogeneous ν τ
    (fun i => (NonGaussian.Threshold.state_of_free hν).stationary (Block.center 0 l i)) ?_
  intro i σ j
  change P.read σ (i + j) = P.read (τ i σ) j
  rw [h.repeated σ (i+j),h.repeated (τ i σ) j]
  unfold τ
  rw [Spin.shift_shift]
  simp only [Block.center,zero_add,smul_add]

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {A E : Type} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [NormedAddCommGroup E] {q r m L a n N : ℕ}
    {ψ : RealTest} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ τ freq z t κ : ℝ} {g : ↥(box N) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {h : Tag.Fits ν ε f R e d}
    {hψ : Stair.Interior ψ} {φ : Group3 →* Equiv.Perm A}
    {D : (Tag.Slot (Piece.Row q r) ↥(box N) → ℝ) → Law (A × Tag.Bits)}

omit [Nonempty A] in
theorem push_letters {i : ℕ} (hi : Chain.accepted ν g m z t L i) :
    (Lookup.channel ψ f g m z D).push (Lookup.letters hν S h ψ freq g m z t D L i) =
      Lookup.letters hν S h ψ freq g m z t D L (i+1) := (ite_eq_left hi).symm

/-- All hypotheses on one window of the actual chain. -/
theorem stage_window (hm : 1 ≤ m) {s : ℕ} (hs : 2 ≤ s) (hsm : s ≤ m)
    (hmargin : ∀ b i, Mask.coefficient m (Tag.menu ψ f) g b i ≠ 0 → gap 0 i+s ≤ m)
    (u : Lookup.Joint hν hS h hψ freq δ τ g m z t (1/2) D) (hφ : Adapted f R φ) (hinv : Invariant ψ)
    (hk : Compatible (bits φ) (Lookup.channel ψ f g m z D)) (hd : Lookup.Balanced D)
    (hacc : ∀ i < n+1, Chain.accepted ν g m z t L (a+i))
    (hrep : ∀ i, Reported ν (Lookup.letters hν S h ψ freq g m z t D L (a+i))
      (Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z D L (a+i)) κ ε)
    {C η : ℝ} {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E}
    (hlow : ∀ l < n, ∀ x, low l x ∈ Even ν)
    (hrem : ∀ l < n, Removal (Even ν) (mesh m L a l) (m*mesh m L a l) C η (low l) (coef l)) :
    Stage ν m s n (Lookup.channel ψ f g m z D) (uniform (A × Tag.Bits)) (bits φ)
      (fun i => Chain.radius m L (a+i))
      (fun i => Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z D L (a+i))
      (fun i => Lookup.letters hν S h ψ freq g m z t D L (a+i)) κ ε C η low coef
      (fun i => {V | Gain.Tangent (Chain.radius m L (a+i+1)) V}) where
  interior := Lookup.interior ψ f g m z D
  one_le := by omega
  le := hsm
  grow _ := rfl
  rule i hi σ := by
    have h₁ : Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z D L (a+i+1) =
        (one (Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z D L (a+i)) m
          (Terminal.rule (Lookup.interior ψ f g m z D))).output := ite_eq_left (hacc i hi)
    exact congrArg (fun P : Sensor (A × Tag.Bits) 0 _ => P.read σ) h₁
  central := by
    rw [Lookup.rule]
    exact central hmargin
  natural := Table.natural _ hk
  covariant i := Table.masked_turn hν hS h hψ hφ hinv _ freq hk L (a+i)
  continuous i := Lookup.masked_continuous hν hS h hψ (Chain.accepted ν g m z t L) freq g m z D L (a+i)
  reported := hrep
  homogeneous i := stationary hν (hrep i)
  push i hi := Table.push_letters (hacc i hi)
  member _ V hc hs hz hv := ⟨hc,hs,hz,colored_of_covariant hv⟩
  course := Table.course hm hs hsm hmargin (fun l hl => hacc l (Nat.lt_succ_of_le hl))
    (fun l _ => u.rule.admissible (fun _ hi => hi) (a+l+1)) (fun l hl => hacc (l+1) (by omega))
    u.signed hd (fun _ _ _ => rfl) hlow hrem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table
