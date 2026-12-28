module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Read

/-! Use the same test list in the ideal tagged sensor and in
the normalized coarse letter update. The auxiliary windows enter
only in the latter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory Filter Critical Scaling
open Layer.Match Layer.Band
open UniqueCFT.Report (Law)
open Piece (Row)
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype A] {q : ℕ} {S : LatticeFamily}
    (ν : ProbabilityMeasure Ω) (ψ : RealTest) (f : I → RealTest)
    (R : Vector I → Law A) (hR : ∀ a, Continuous fun x => (R x).mass a)
    (e : Gain) (freq : ℝ)

def menu (k : Option I × Fin 2) := tests ψ f k.1

def ideal (L : ℕ) :=
  Stair.sensor ν 0 L (menu ψ f) Prod.snd (channel e R freq) (channel_continuous e R freq hR)

theorem ideal_calibrated (L : ℕ) :
    Calibrated (ideal ν ψ f R hR e freq L) e freq (Stair.window ν L ψ) := by
  intro σ i
  exact marginal_response e (R 0) _ _ _

theorem ideal_read (hS : IsRawField S) (hψ : Stair.Interior ψ) (hf : ∀ i, Stair.Interior (f i))
    (L : ℕ) (σ : Ω) (i : Site) :
    (ideal ν ψ f R hR e freq L).read σ i = channel e R freq (fun k => Bump.scale ν L *
      S (Bump.mesh L) σ (Bump.translate i (componentTest (N := 2) k.2 (tests ψ f k.1)))) := by
  refine congrArg (channel e R freq) (funext fun k => ?_)
  exact Stair.field_raw ν hS (tests_zero hψ hf k.1) L i k.2 σ

theorem Calibrated.marked {P Q : Sensor (A × Bits) 0 q} {ν : ProbabilityMeasure Ω}
    {e : Gain} {ψ : RealTest} {freq δ : ℝ}
    (h : Calibrated Q e freq (Stair.window ν q ψ)) (ha : Aligned q P.read)
    (hd : (∫ σ, P.distance Q 0 σ ∂ν.toMeasure) ≤ δ) :
    Stair.Marked ν ψ e.val freq δ P mark (Tag.average P) :=
  ⟨ha.vector,ha.marker,h.bound hd 0⟩

theorem ideal_marked (L : ℕ) {δ : ℝ} (hd : 0 ≤ δ) :
    let Q := ideal ν ψ f R hR e freq L
    Stair.Marked ν ψ e.val freq δ Q mark (average Q) := by
  have hc := ideal_calibrated ν ψ f R hR e freq L
  exact ⟨hc.aligned.vector,hc.aligned.marker,hc.initial ν hd 0⟩

variable [Fintype I] [Fintype J] (g : J → RealTest) (m : ℕ) (z t : ℝ)

def update :=
  Stair.update m (mark (A := A)) z (menu ψ f) Prod.snd (channel e R freq) g t

theorem update_eq : update ψ f R e freq g m z t =
    kernel (fun i => Stair.stencil m (tests ψ f i)) (fun j => Stair.stencil m (g j))
      m z t e freq R := by
  have he : Stair.coefficient m (menu ψ f) g =
      weights (fun i => Stair.stencil m (tests ψ f i)) (fun j => Stair.stencil m (g j)) := by
    funext k
    cases k <;> rfl
  rw [update,Stair.update,he]
  rfl

theorem Aligned.updated {L : ℕ} {P : Sensor (A × Bits) 0 L}
    (h : Aligned L P.read) (n : ℕ) :
    Aligned (Tree.combine (Tree.extent m n) L)
      (Tree.iterate (update ψ f R e freq g m z t) P n).output.read := by
  rw [update_eq]
  exact h.iterate _ _ _ _ _ _ _ _ _

theorem update_lower :
    ∃ a : ℝ, 0 < a ∧ ∀ i w b, a ≤ (update ψ f R e freq g m z t i w).mass b := by
  obtain ⟨a,ha,h⟩ := channel_lower e R freq
  exact ⟨a,ha,fun _ _ _ => h _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
