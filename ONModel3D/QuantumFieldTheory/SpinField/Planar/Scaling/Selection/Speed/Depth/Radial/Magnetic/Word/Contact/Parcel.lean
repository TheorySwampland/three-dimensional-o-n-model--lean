module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Diameter

/-! Place all marked sites on the common survey input and separate
their reference scales from the chosen finest mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram Reference
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Survey (extentBox thickness shell Admissible Isolated Index)
open Seed (Stencil)
open Magnetic.Word.Cross (Place)
open Recovery.Layer.Band.Tree (extent)
open Selection.Return.Local.Digit.Hole (ancestor)
open QFTInfra.Foundation (radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Filter Finset
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {A : Type} [Fintype A]
    {b : Book κ} {t : F.Tone} {m g j k : ℕ} {K : Channel (width m) A}
    {ε : ℝ}

abbrev sizeBox (m : ℕ) := 6*(1+11*width m)

structure Parcel (m g k j : ℕ) (K : Channel (width m) A) (w : List Signal.Mark) : Prop where
  count : w.length ≤ j
  gaps : Admissible m g k (6*extentBox m j) (thickness 4 j) w
  inside : Survey.sites K (shell m g (thickness 4 j)) w ⊆ box (extentBox m j)

theorem parcels (F : Flow.Frame κ) (hm : F.period = (width m:ℝ))
    (hc : Meet.Mixing.Interior K) (hτ : b.unit.val ≤ 1) (he : 0 ≤ ε)
    (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε) (k : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      ∀ w, Ready ε t j w → Parcel m g k j K (marks b t j w) := by
  have hb := F.period_gt.trans_eq hm
  obtain ⟨D,hD,hd⟩ := Short.sizes b.unit hτ F
  obtain ⟨C,hC,ha⟩ := enlarge (F := F)
    (Survey.annular hb (show 0 < sizeBox m by unfold sizeBox; positivity) k hε) hD
  refine ⟨C,hD.trans hC,fun t j hj w hw => ?_⟩
  have hn : (marks b t j w).length ≤ j := (marks_length w).trans_le hw.length
  rw [marks,Stencil.code b.unit t w hm j hw.safe] at hn ⊢
  let u := Stencil.drawn b.unit t w
  have hs := Stencil.separate_drawn b.unit t w hτ he hw.safe
  have hr (i) : (width m:ℝ)^(-(j:ℝ)/3) ≤ (u.d i).val ∧ (u.d i).val ≤ width m := by
    dsimp only [u,Stencil.drawn]
    rw [Short.size_eq,← hm]
    exact hd t j ((Layer.later (F.size_nonneg t) hC).trans hj) _
      (hw.safe.allowed _ (Multiset.mem_toList.mp (List.get_mem _ i)))
  have hv := ha t j hj _ u hs (fun i => (hr i).1)
  rw [sizeBox,mul_assoc] at hv
  refine ⟨hn,hv,?_⟩
  exact Survey.enclosed hc hb hg u (fun i => by
    rw [← hm]
    exact Signal.place_le t _ (hw.safe.allowed _ (Multiset.mem_toList.mp (List.get_mem _ i))))
      (fun i => (hr i).2) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
