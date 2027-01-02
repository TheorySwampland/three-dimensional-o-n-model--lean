module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Window

/-! A sequence has to be controlled at every exponential rate. This leaves room to multiply two such sequences before choosing the final discount. -/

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

def Stacked (l : Filter ℕ) (D : ℕ → Family ℕ X A) : Prop :=
  ∀ k : ℕ, k ≠ 0 → ∃ P, Encodes k D P ∧ BoundedCoeff l P

def Parallel (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (D D' : ℕ → Family ℕ X A) :
    Prop :=
  ∀ k : ℕ, k ≠ 0 → ∃ P P', Encodes k D P ∧ Encodes k D' P' ∧
    BoundedCoeff l P ∧ BoundedCoeff l P' ∧ Modulo l w v P P'

theorem unique_encoding {P' : Family ℕ X (Flow.Seq A)}
    (h : Encodes k D P) (h' : Encodes k D P') : P = P' := by
  funext s n
  ext1 x
  exact Flow.Seq.ext fun i => (h s n x i).trans (h' s n x i).symm

theorem Stacked.of_light (h : Light l D) (hc : ∀ s, ∃ L, ∀ i ≥ L, D i s = 0) :
    Stacked l D := by
  intro k hk
  obtain ⟨P,he⟩ := encode k hc
  exact ⟨P,he,he.bounded hk (h _ (lag_rate_pos hk))⟩

theorem Stacked.constant [CompleteSpace A] {p : Family ℕ X A} (h : BoundedCoeff l p) :
    Stacked l (fun _ => p) := fun k _ =>
  ⟨_,repeated_encoded k p,bounded_linear _ h⟩

theorem Stacked.advance (h : Stacked l D) : Stacked l (fun i => D (i+1)) := by
  intro k hk
  obtain ⟨P,he,hb⟩ := h k hk
  exact ⟨_,he.advance hk,bounded_linear _ hb⟩

theorem encoded_add {P' : Family ℕ X (Flow.Seq A)}
    (h : Encodes k D P) (h' : Encodes k D' P') :
    Encodes k (fun i => D i + D' i) (P+P') := by
  intro s n x i
  change P s n x i + P' s n x i = discount k i • (D i s n x + D' i s n x)
  rw [h s n x i,h' s n x i,smul_add]

theorem Stacked.add (h : Stacked l D) (h' : Stacked l D') :
    Stacked l (fun i => D i + D' i) := by
  intro k hk
  obtain ⟨P,he,hb⟩ := h k hk
  obtain ⟨Q,he',hb'⟩ := h' k hk
  exact ⟨_,encoded_add he he',bounded_add hb hb'⟩

theorem Stacked.product (h : Stacked l D) (M : A →L[ℝ] B →L[ℝ] C)
    (h' : Stacked l H) : Stacked l (fun i => Series.product M (D i) (H i)) := by
  intro k hk
  have h₂ := mul_ne_zero two_ne_zero hk
  obtain ⟨P,he,hb⟩ := h _ h₂
  obtain ⟨Q,he',hb'⟩ := h' _ h₂
  exact ⟨_,pair_encoded M he he',Series.bounded _ hb hb'⟩

theorem Stacked.chain {D : ℕ → Family ℕ X (B →L[ℝ] C)}
    {H : ℕ → Family ℕ X (A →L[ℝ] B)} (h : Stacked l D) (h' : Stacked l H) :
    Stacked l (fun i => D i ⋄ H i) :=
  h.product (ContinuousLinearMap.compL ℝ A B C) h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
