module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Translate

/-! Two-sided bounded drift congruence is stable under a common shift, finite sums, and pointwise continuous bilinear operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Lag
open Lag.Ordinary (Encodes Light)
open Period (Stacked Parallel)
open Resolve (Both branch pair pair_bound)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X E V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k C : ℕ}
    {D H : ℤ → Family ℕ X E} {p : Family ℕ X E}

def Paired (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (D H : ℤ → Family ℕ X E) : Prop :=
  Parallel l w v (fun i => D (i:ℤ)) (fun i => H (i:ℤ)) ∧
  Parallel l w v (fun i => D (-(i:ℤ))) (fun i => H (-(i:ℤ)))

theorem Paired.restrict (h : Paired l w v D H) (hw : PositiveScale l w)
    {f : ℕ → ℤ} (hf : ∀ i, (f i).natAbs ≤ i+C) :
    Parallel l w v (fun i => D (f i)) (fun i => H (f i)) := by
  intro k hk
  obtain ⟨P,P',he,he',hP,hP',hm⟩ := h.1 k hk
  obtain ⟨Q,Q',hg,hg',hQ,hQ',hn⟩ := h.2 k hk
  have hh := pair_congruence hw hm hn
  exact ⟨_,_,encoded hk hf he hg,encoded hk hf he' hg',
    bounded_linear _ (pair_bound hP hQ),bounded_linear _ (pair_bound hP' hQ'),
    Move.read_modulo _ hw hh⟩

theorem Paired.shift (h : Paired l w v D H) (hw : PositiveScale l w) (j : ℤ) :
    Paired l w v (fun i => D (j+i)) (fun i => H (j+i)) := by
  constructor
  · exact h.restrict hw (f := fun i => j + (i:ℤ)) (C := j.natAbs) fun _ => by omega
  exact h.restrict hw (f := fun i => j + -(i:ℤ)) (C := j.natAbs) fun _ => by omega

theorem Paired.fixed [CompleteSpace E] (hw : PositiveScale l w) (hp : BoundedCoeff l p) :
    Paired l w v (fun _ => p) (fun _ => p) :=
  ⟨Parallel.constant hw hp hp (Modulo.refl _ _),Parallel.constant hw hp hp (Modulo.refl _ _)⟩

theorem Paired.add {D' H' : ℤ → Family ℕ X E} (h : Paired l w v D H)
    (h' : Paired l w v D' H') : Paired l w v (D+D') (H+H') :=
  ⟨h.1.add h'.1,h.2.add h'.2⟩

theorem Paired.product {D' H' : ℤ → Family ℕ X V} (h : Paired l w v D H)
    (M : E →L[ℝ] V →L[ℝ] F) (h' : Paired l w v D' H') :
    Paired l w v (fun i => Series.product M (D i) (D' i))
      (fun i => Series.product M (H i) (H' i)) :=
  ⟨h.1.product M h'.1,h.2.product M h'.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
