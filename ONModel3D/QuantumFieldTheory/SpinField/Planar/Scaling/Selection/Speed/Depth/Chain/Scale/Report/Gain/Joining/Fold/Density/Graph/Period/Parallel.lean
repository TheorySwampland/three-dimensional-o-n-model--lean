module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Stack

/-! Congruences of whole discounted sequences are stable under simultaneous advancement, pointwise products and the algebra of the displacement ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Lag.Ordinary
open scoped Topology

variable {X A B C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ}
    {P : Family ℕ X (Flow.Seq A)} {Q : Family ℕ X (Flow.Seq B)}
    {D : ℕ → Family ℕ X A} {H : ℕ → Family ℕ X B}
    {D' D'' : ℕ → Family ℕ X A} {H' : ℕ → Family ℕ X B}

theorem Parallel.left (h : Parallel l w v D D') : Stacked l D := by
  intro k hk
  obtain ⟨P,_,he,_,hb,_⟩ := h k hk
  exact ⟨P,he,hb⟩

theorem Parallel.symm (h : Parallel l w v D D') : Parallel l w v D' D := by
  intro k hk
  obtain ⟨P,Q,he,he',hb,hb',hm⟩ := h k hk
  exact ⟨Q,P,he',he,hb',hb,hm.symm⟩

theorem Parallel.right (h : Parallel l w v D D') : Stacked l D' := h.symm.left

theorem Stacked.refl (h : Stacked l D) : Parallel l w v D D := by
  intro k hk
  obtain ⟨P,he,hb⟩ := h k hk
  exact ⟨P,P,he,he,hb,hb,Modulo.refl _ _⟩

theorem Parallel.trans (h : Parallel l w v D D') (h' : Parallel l w v D' D'') :
    Parallel l w v D D'' := by
  intro k hk
  obtain ⟨P,Q,he,he',hb,_,hm⟩ := h k hk
  obtain ⟨Q',U,hq,hu,_,hb',hm'⟩ := h' k hk
  rw [unique_encoding hq he'] at hm'
  exact ⟨P,U,he,hu,hb,hb',hm.trans hm'⟩

theorem Parallel.constant [CompleteSpace A] {p q : Family ℕ X A} (hw : PositiveScale l w)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (h : Modulo l w v p q) :
    Parallel l w v (fun _ => p) (fun _ => q) := fun k _ =>
  ⟨_,_,repeated_encoded k p,repeated_encoded k q,bounded_linear _ hp,bounded_linear _ hq,
    Move.read_modulo _ hw h⟩

theorem Parallel.advance (h : Parallel l w v D D') (hw : PositiveScale l w) :
    Parallel l w v (fun i => D (i+1)) (fun i => D' (i+1)) := by
  intro k hk
  obtain ⟨P,Q,he,he',hb,hb',hm⟩ := h k hk
  exact ⟨_,_,he.advance hk,he'.advance hk,bounded_linear _ hb,bounded_linear _ hb',
    Move.read_modulo _ hw hm⟩

theorem Parallel.add {U U' : ℕ → Family ℕ X A} (h : Parallel l w v D D')
    (h' : Parallel l w v U U') : Parallel l w v
      (fun i => D i + U i) (fun i => D' i + U' i) := by
  intro k hk
  obtain ⟨P,Q,he,he',hb,hb',hm⟩ := h k hk
  obtain ⟨T,S,hu,hu',hd,hd',hn⟩ := h' k hk
  exact ⟨_,_,encoded_add he hu,encoded_add he' hu',bounded_add hb hd,bounded_add hb' hd',
    hm.add hn⟩

theorem Parallel.product (h : Parallel l w v D D') (M : A →L[ℝ] B →L[ℝ] C)
    (h' : Parallel l w v H H') :
    Parallel l w v (fun i => Series.product M (D i) (H i))
      (fun i => Series.product M (D' i) (H' i)) := by
  intro k hk
  have h₂ := mul_ne_zero two_ne_zero hk
  obtain ⟨P,Q,he,he',hb,hb',hm⟩ := h _ h₂
  obtain ⟨T,S,hu,hu',hd,hd',hn⟩ := h' _ h₂
  exact ⟨_,_,pair_encoded M he hu,pair_encoded M he' hu',
    Series.bounded _ hb hd,Series.bounded _ hb' hd',
    (hm.left _ hd).trans (hn.right _ hb')⟩

theorem Parallel.chain {D D' : ℕ → Family ℕ X (B →L[ℝ] C)}
    {H H' : ℕ → Family ℕ X (A →L[ℝ] B)}
    (h : Parallel l w v D D') (h' : Parallel l w v H H') :
    Parallel l w v (fun i => D i ⋄ H i) (fun i => D' i ⋄ H' i) :=
  h.product (ContinuousLinearMap.compL ℝ A B C) h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
