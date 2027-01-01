module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Axis.Shift
import Mathlib.Tactic.Linarith

/-! The wall estimates for the actual long template hold for any
prescribed lower cutoff at the current and all fixed shifted visits. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Filter Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open NonGaussian
open Radial.Magnetic.Word

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (g : Template s e u y R A b j c d)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {s₀ ℓ β M C δ : ℝ} {w J : ℕ → ℝ}
    {H : ℝ → ℝ}

attribute [local instance] Template.book_finite

set_option maxHeartbeats 1100000 in
theorem Template.cores (h : Wall hν S p s R e c d A M C δ (b^j))
    (hRA : 2 ≤ R.val*A) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hJ : Common (Depth.visit ν S p Q s₀ ℓ) w J) (a n₀ : ℕ) :
    ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, ∀ t : g.frame.Tone,
      g.frame.size t ≤ Meet.Weight.threshold w J n →
      TreeJet.Axis.Core hν g.book e R (b^j) (time s₀ ℓ (n+a)) t M C (3+6*δ) n₀ := by
  obtain ⟨U,hU,hE⟩ := h.effective g.frame.ends.unit
  have hA : 32 ≤ g.frame.protect := by rw [g.protect]; linarith only [h.ready.protect]
  have hB : g.frame.protect^2 < ((b^j:ℕ):ℝ) := by rw [g.protect]; exact h.ready.ratio
  have hR : R.val ≤ 1 := by linarith only [g.small]
  have h₁ : 2 ≤ R.val*g.frame.protect := by rwa [g.protect]
  have hb : g.book.hi < R.val := by
    change R.val/16 < R.val
    linarith only [show 0 < R.val from R.property]
  exact TreeJet.Axis.shifted hν g.book e R a hS hp hℓ hβ hH hv hw hJ hA hB g.ratio hR h₁
    hb hU hE n₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
