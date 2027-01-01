module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Exterior

/-! Both the true rim report and its pairing with the new letters fit one translated fine box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

open Real (exp)

theorem point_eq {Ω : Type} {u : Ω → I} {x y : Ω} (h : u x = u y) :
    (point u).mass x = (point u).mass y :=
  congrArg (point (id : I → I)).mass h

structure Place (m B j h : ℕ) (a : Cell) : Prop where
  thick : j^3 ≤ h
  radial : (a.cost h:ℝ) ≤ exp (B*(j:ℝ))
  centered : ‖a.z‖ ≤ exp (B*(j:ℝ))
  translated : ‖Block.center 0 m a.z‖ ≤ exp (B*(j:ℝ))
  narrow : a.cost h * width m + m ≤ j^B

variable (hp : Place m B j h a)
include hp

omit [Fintype A] in
theorem Place.room (hv : V ⊆ box (Probe.size B j)) : Track.Room B j a h V :=
  ⟨hp.thick,hp.radial,hp.centered,hv⟩

omit [Fintype A] in
theorem Place.localize [Nonempty A] (F : Kernel (↥V → A) I)
    (hf : ∀ x y, (∀ v : ↥V, Block.index 0 m v.val ∈ a.rim h → x v = y v) →
      F.mass x = F.mass y) : Near B j F := by
  let U := V ∩ Block.ball 0 m a.z (a.cost h)
  have hu : U ⊆ V := inter_subset_left
  refine ⟨_,hp.translated,_,hp.narrow,U,inter_subset_right,hu,?_⟩
  apply F.lift
  intro x y he
  exact hf x y fun v hv =>
    congrFun he (⟨v.val,mem_inter.mpr ⟨v.property,Block.mem_ball.mpr hv⟩⟩ : ↥U)

omit hp [Fintype A] in
theorem restriction {x y : ↥V → A} (ht : T ⊆ V)
    (hin : ∀ v ∈ T, Block.index 0 m v ∈ U)
    (he : ∀ v : ↥V, Block.index 0 m v.val ∈ U → x v = y v) :
    project ht x = project ht y :=
  funext fun v => he ⟨v.val,ht v.property⟩ (hin _ v.property)

theorem Place.near [Nonempty A] (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ V)
    (ht : T ⊆ V) (hin : ∀ v ∈ T, Block.index 0 m v ∈ a.core) :
    Near B j (report hs) ∧ Near B j (add (report hs) ((point (project (A := A) ht)).along Prod.fst)) := by
  have h₁ (x y : ↥V → A) (he : ∀ v : ↥V, Block.index 0 m v.val ∈ a.rim h → x v = y v) :
      (report hs).mass x = (report hs).mass y := by
    simp only [report,restriction hs (fun _ hv => inside hc hv) he]
  refine ⟨hp.localize _ h₁,hp.localize _ ?_⟩
  intro x y he
  have h₂ := restriction ht (fun v hv => a.core_subset h (hin v hv)) he
  funext j
  exact congrArg₂ (· * ·) (congrFun (h₁ _ _ he) j.1) (congrFun (point_eq h₂) j.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
