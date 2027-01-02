module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Substitution

/-! Recover a full sequence of actual inverses and its comparison with the undisplaced inverse. The estimates use convergence of the constant matrices only, so the result is uniform in the Taylor order used for reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move PowerSeries WordJet
open Reconcile.Projection (capture coeff_jet capture_inverse jet_linear)
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}

local notation "Op" => (κ → ℝ) →L[ℝ] κ → ℝ
variable {P : Family ℕ X ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {D : ℤ → Family ℕ X ((κ → ℝ) →L[ℝ] κ → ℝ)} {o : (κ → ℝ) →L[ℝ] κ → ℝ}
    {a : FormalMultilinearSeries ℝ ((κ → ℝ) →L[ℝ] κ → ℝ) ((κ → ℝ) →L[ℝ] κ → ℝ)}

open Period (Parallel)

theorem compare (hw : PositiveScale l w) (h : State l w v D P o)
    (hu : IsUnit o) (ha : HasFPowerSeriesAt _root_.Ring.inverse a o) :
    Paired l w v (fun j => atTable a o (D j)) (fun _ => atTable a o P) ∧
    ∀ᶠ s in l, ∀ j x,
      matrix (D j) s x * matrix (atTable a o (D j)) s x = 1 ∧
      matrix (atTable a o (D j)) s x * matrix (D j) s x = 1 := by
  have he := sampled_inverse (X := X) hu ha
  have hp : IsIdentity l (atTable a o P ⋄ P) := by
    filter_upwards [h.base.eventually he] with s hs n x
    exact right s x (hs P s rfl x).2 n
  have hi : ∀ᶠ s in l, ∀ j x,
      matrix (D j) s x * matrix (atTable a o (D j)) s x = 1 ∧
      matrix (atTable a o (D j)) s x * matrix (D j) s x = 1 := by
    refine (all_iff (P := fun s j => ∀ x,
      matrix (D j) s x * matrix (atTable a o (D j)) s x = 1 ∧
      matrix (atTable a o (D j)) s x * matrix (D j) s x = 1)).mp ?_
    exact (h.limit.eventually he).mono fun z hz x => hz (D z.2) z.1 rfl x
  have hb : BoundedCoeff l (atTable a o P) :=
    (Evaluates.field ha h.bounded h.base hw.zero).bounded
  have hh (g : ℕ → ℤ) (hg : ∀ i, (g i).natAbs = i)
      (hr : Parallel l w v (fun i => D (g i)) (fun _ => P)) :
      Parallel l w v (fun i => atTable a o (D (g i))) (fun _ => atTable a o P) :=
    cancel hw hr (post_stack h hw ha hg) hb
      (hi.mono fun s hs i n x => right s x (hs (g i) x).1 n) hp
  exact ⟨⟨hh (fun i => i) (fun _ => Int.natAbs_natCast _) h.paired.1,
    hh (fun i => -(i:ℤ)) (fun _ => by simp) h.paired.2⟩,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
