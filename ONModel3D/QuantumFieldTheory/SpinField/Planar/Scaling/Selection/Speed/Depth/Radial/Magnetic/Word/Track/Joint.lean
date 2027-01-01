module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Private

/-! Read the current base and both private outcomes directly from the original fine law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (combine power extract)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Meet.Separation (transition)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (Gate Joint crop add triple stage outcome)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h N D : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {a : Cell}
    (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ S)

variable (hS : S ⊆ box (2*D)) (P : Place D (a.cost h) N m) (hH : a.cost h ≤ N)
local notation "Ω" => Full A A m (a.cost h) N
local notation "R" => Meet.Terminal.rule hc

variable (F : Kernel (↥S → A) I) (G : Kernel ((↥S → A) × (↥(a.rim h) → A)) J)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
local notation "Q" => Cross.actual R q.toMeasure hH
local notation "E" => Kernel.pair (near hS P F) (far hS P G)
local notation "W" => Kernel.law E Q
local notation "T" => triple (report hs) (F.along Prod.fst) G

theorem joint (hq : Homogeneous q) (hz : P.z = width m • a.z) :
    Joint W (P.view ∘ Prod.fst) (fun x => code A a h x.1.1)
      (fun x => x.2.1) (fun x => x.2.2) q hS (report hs) (F.along Prod.fst) G :=
  (gate hc hs hS P hH hq hz).add _ (fun _ => rfl)

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem nonneg : ∀ x, 0 ≤ W x := by
  apply Kernel.positive
  exact fun x => mul_nonneg MeasureTheory.measureReal_nonneg
    ((transition R (extract hH x.2)).positive x.1).le

omit [Nonempty A] in
theorem sheet (hq : Homogeneous q) :
    Push W (entries q (box (4*D))) (P.view ∘ Prod.fst) := by
  intro g
  exact ((E).first Q (g ∘ P.view)).trans (Cross.view_push P _ hq hH g)

theorem origin (hq : Homogeneous q) (hz : P.z = width m • a.z) :
    Push W (outcome q T) (fun x => (code A a h x.1.1,x.2.1,x.2.2)) :=
  (joint hc hs hS P hH F G hq hz).main.push

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
