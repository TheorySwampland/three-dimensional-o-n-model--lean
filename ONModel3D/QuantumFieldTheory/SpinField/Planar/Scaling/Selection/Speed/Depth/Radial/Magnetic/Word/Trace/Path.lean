module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Frame

/-! A path is read from the coarsest occupied cell down. Every extension adds the actual fine cluster in the presence of the whole earlier record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density)
open Magnetic.Word.Track (report Sides)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T : Finset Site} {a : Cell} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}

inductive Path (K : Channel (width m) A) (B j : ℕ) :
    ℕ → ℤ → {S : Finset Site} → {I : Type} → [Fintype I] → Kernel (↥S → A) I → Prop where
  | start {S : Finset Site} {I : Type} [Fintype I] {i : ℤ} {F : Kernel (↥S → A) I}
      (hb : Support B j i S) (hn : Near B j F) : Path K B j 0 i F
  | post {S T : Finset Site} {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {i : ℤ}
      {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
      (hb : Support B j i S) (h : Post G F)
      (prior : Path K B j n i G) : Path K B j (n+1) i F
  | step {S : Finset Site} {I : Type} [Fintype I] {n : ℕ} {i : ℤ}
      {F : Kernel (↥S → A) I} (hb : Support B j i (K.support S)) (prior : Path K B j n (i+1) F) :
      Path K B j (n+1) i (advance K F)
  | read {S : Finset Site} {I J : Type} [Fintype I] [Fintype J] {n h : ℕ} {i : ℤ}
      {F : Kernel (↥S → A) I} {a : Cell} (hs : K.support (a.rim h) ⊆ S)
      (G : Kernel ((↥S → A) × (↥(a.rim h) → A)) J)
      (hb : Support B j i S) (hr : Track.Room B j a h S)
      (hf : Sides m a h F G)
      (hd : Near B j (report (K := K) (a := a) (h := h) hs)) (hu : Near B j (add (report (K := K) (a := a) (h := h) hs) (F.along Prod.fst)))
      (prior : Path K B j n i (add (report (K := K) (a := a) (h := h) hs) G)) :
      Path K B j (n+1) i (triple (report (K := K) (a := a) (h := h) hs) (F.along Prod.fst) G)

theorem Path.support (h : Path K B j n i F) : Support B j i S := by
  cases h <;> assumption

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace
end
