module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Physical

/-! Test the exterior increment with a centered output word and
a bounded score. The two reports share precisely the punctured
smaller window, while the larger word is used only by the score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit (source)
open Meet.Reading.Orbit.Insertion (moment Supported)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {q : Letters A} {K : Channel (width m) A} (hk : K.push q = q)
    {S T U J : Finset Site} {B : ℝ}
local notation "Y" => Hilbert.tests q

open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract extra outer glue)
open Meet.Separation (Outside)
open Exterior (curtain projection step restrict_eq)
open Letter.Packet.Field (Model)
variable {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}

def Contrast (q : Letters A) (p n N : ℕ) (hn : n ≤ N) (B δ : ℝ) :=
  ∀ (F : Word A n → ℝ) (G : Outside A p N → ℝ),
    (∀ x, |F x| ≤ B) → (∀ x, |G x| ≤ 1) →
    (∀ g : Outside A p n → ℝ, ∑ y, entries q (box n) y * (F y * g (extra p y)) = 0) →
      |∑ y, entries q (box N) y * (F (extract hn y) * G (extra p y))| ≤ δ

theorem probe {n D : ℕ} {δ : ℝ} (h : Contrast v.q (D/2) (4*n) (4*(n+1))
    (by omega) (2*B) δ) (f : Word A (2*n) → ℝ) (hf : ∀ x, |f x| ≤ B) :
    moment 1 (step v D n (cylinder v.fixed f)) ≤ δ := by
  let x := cylinder v.fixed f
  have hn : 4*n ≤ 4*(n+1) := by omega
  have hs : box (2*n) ⊆ box (4*n) := Cut.box_subset (by omega)
  have ht : curtain D n ⊆ box (4*n) := sdiff_subset
  have hu : curtain D n ⊆ curtain D (n+1) := sdiff_subset_sdiff (Cut.box_subset hn) le_rfl
  obtain ⟨F,hF,h₀,he⟩ := centered v.fixed hs ht f hf
  have ha : Supported (curtain D (n+1)) (step v D n x) :=
    (Exterior.project_local _ _).sub ((Exterior.project_local _ _).mono hu)
  obtain ⟨G,hG,hg⟩ := sign_test v.fixed ha
  let z := (Hilbert.tests v.q).expand (curtain D (n+1)) G
  have hz : (source v.fixed).localize (curtain D (n+1)) z = z :=
    (source v.fixed).localize_expand (Subset.refl _) _
  refine hg.le.trans (le_trans ?_ (h F G hF hG h₀))
  change ⟪(step v D n x).val,z⟫ ≤
    |∑ y, entries v.q _ y * (F (project (Cut.box_subset hn) y) *
      G (project (show curtain D (n+1) ⊆ box (4*(n+1)) from sdiff_subset) y))|
  rw [read_product v.fixed,he,step,Submodule.coe_sub,Exterior.projection,Exterior.projection,
    restrict_eq,restrict_eq,inner_sub_left,localize_inner v.fixed,hz,inner_sub_left]
  exact le_abs_self _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
