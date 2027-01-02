module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Signed
import Mathlib.Tactic.Positivity

/-! One uniform estimate for the two sets of measured samples. The
length-zero pairing and the positive-length bridge use the same arm
length to set their inner reference time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset Network Network.Flow
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Mark.Group (pattern)
open Mark.Orbit (polarity)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ}
open Eliminate (Label low averaged turnList turnList_averaged)
open Finsupp (linearCombination)
open scoped RealInnerProductSpace

variable [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {b : Mark.Book κ} {c : κ → Label b.lo b.hi →₀ ℝ}
    {d : κ → Mobius.Table.Outside →₀ ℝ}

open Filter Meet WordJet
open scoped Topology
open Meet.Graph (Entries)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Actual.Ancestor.Shift.Scale (Bounded Rapid constant)

variable {X : Type} {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (Y →L[ℝ] ℝ)))}
    {z : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)} {g : Filter ℕ} {w J : ℕ → ℝ}

theorem samples (he : F.ends = b.ends)
    (hc : b.left = averaged s.system s.orthogonal e c)
    (hd : b.right = averaged s.system s.orthogonal e d)
    {N : Tuning κ} (hp : F.Paid N F.bound) (hf : Fit F)
    {v : ℝ} (ht : Slot.Placement F v) (o : F.Tables) (u : Wide)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (hR : Meet.Trajectory.Growth g (fun s => layer (R s))) (hz : ∀ s, R s 0 = 0)
    (hb : BoundedCoeff g z) (hr : Respects g (Meet.Weight.actual w J) F z)
    (D k : ℕ) :
    ∃ U V : ℕ → ℝ, Bounded g w U ∧ Rapid g w V ∧
      ∀ᶠ m in g, 0 ≤ U m ∧ ∀ l < 2 * depth w D m, ∀ x : X, ‖x‖ ≤ 1 →
      ∀ j, j = 0 ∨ j = l+1 →
        let A := scaled F (words o u l (Lag.Clock.sample R z m k) x) j
        Entries (testNorm k 1) A (U m) ∧
        ∀ a, Entries (testNorm k 1) (conjugate (rotation s e a) A - A) (V m) := by
  obtain ⟨L,hL⟩ := length_bound F
  obtain ⟨H,hH,hshift⟩ := schedule hf hw D
  obtain ⟨U,V,hU,hV,h⟩ := signed hw hJ hu hn hR hz hb hr hH k L
  have h₁ := constant hw (show 0 ≤ (k:ℝ)+1 by positivity)
  have h₂ := constant hw (total_nonneg F)
  refine ⟨_,_,h₁.mul (h₂.mul hU),h₁.times (h₂.times hV),?_⟩
  filter_upwards [h] with m hm
  have h₀ := zero_le_one.trans hm.1
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (total_nonneg F) h₀),
    fun l hl x hx j hj => ?_⟩
  exact charged s e he hc hd hp h₀ hm.2.1 fun i r =>
    input o u l m R z (Mark.Book.legal_bridge hf i r j) (Mark.Book.tuned_bridge ht i r j)
      (hL i r j) hm.1 hm.2.1 (hm.2.2 _ (hshift m l hl i r j hj)) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
