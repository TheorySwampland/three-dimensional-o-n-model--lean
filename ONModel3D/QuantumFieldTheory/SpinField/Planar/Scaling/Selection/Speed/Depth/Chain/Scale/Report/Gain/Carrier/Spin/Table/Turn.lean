module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Sensor

/-! The compatible action gives the actual covariance on any
mask and the covariance of the finite update on full words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table

open Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant site digit)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Meet.Restart
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

theorem natural {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A}
    {φ : Group3 →* Equiv.Perm A} (hc : Mixing.Interior K) (hk : Compatible φ K) :
    Natural φ (Terminal.rule hc) := by
  intro g i y b
  have h := hk.rule hc g i (carryWord φ g m y) (φ g b)
  have he : (φ g).symm ∘ carryWord φ g m y ∘ digit g.1 m = y := by
    funext j
    change (φ g).symm (φ g (y ((digit g.1 m).symm (digit g.1 m j)))) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [he,Equiv.symm_apply_apply] at h
  exact h.symm

theorem masked_turn {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ε d : ℝ} {e : Tag.Gain} {φ : Group3 →* Equiv.Perm A} {g : J → RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (ha : Adapted f R φ) (hi : Invariant ψ)
    (P : ℕ → Prop) (freq : ℝ) {m : ℕ} {z : ℝ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    (hk : Compatible (bits φ) (Lookup.channel ψ f g m z D)) (L n : ℕ) :
    Covariant (bits φ) (reader (Lookup.masked hν hS h hψ P freq g m z D L n)) := by
  intro u σ i a
  change ((Lookup.masked hν hS h hψ P freq g m z D L n).read (turn u σ) (site u.1 i)).mass
    (bits φ u a) = ((Lookup.masked hν hS h hψ P freq g m z D L n).read σ i).mass a
  have hb (s : ℕ) := Contact.ideal_turn ν h.continuous ha hi e freq s u σ
  induction n generalizing i a with
  | zero =>
    simp only [Lookup.masked,Chain.report,Tagged.original hν hS h hψ freq]
    exact hb _ i a
  | succ n ih =>
    by_cases hn : P n
    · simp only [Lookup.masked,Chain.report,hn,↓reduceIte]
      exact Contact.push_turn (Lookup.interior ψ f g m z D) hk u ih i a
    · simp only [Lookup.masked,Chain.report,hn,↓reduceIte,Tagged.original hν hS h hψ freq]
      exact hb _ i a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table
