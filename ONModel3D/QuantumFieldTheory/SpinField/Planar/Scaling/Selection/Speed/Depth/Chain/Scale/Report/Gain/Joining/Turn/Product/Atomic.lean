module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Match

/-! Absorb each color sign into the corresponding right input before testing the assembled product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial.Place (act stack_mem)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {L : Layout F u v r s P X} {R : Layout F u v r s Q Y}

def Atomic (η : Wide) (g : Group3) (x : Space F u r X) (y : Space F u r Y) :=
  ∃ a : Fiber F u r X, ∃ b : Fiber F u r Y,
    x = Support.point η a ∧ y = polarity g.2 a.val • Support.point η b ∧
      (nodes a.val).image (Cube.item g) = nodes b.val

theorem Matches.atomic (h : Matches g e L R)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (x : ∀ i, Space F u r (P i)) (y : ∀ j, Space F u r (Q j))
    (hx : ∀ i, Atomic η g (x i) (y (e i))) :
    Atomic η g (L.product η hA hu x) (R.product η hA hu y) := by
  choose a ha using hx
  have hb (j : Fin m) : ∃ b : Fiber F u r (Q j),
      y j = polarity g.2 (a (e.symm j)).val • Support.point η b ∧
      (nodes (a (e.symm j)).val).image (Cube.item g) = nodes b.val := by
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    obtain ⟨b,_,hk⟩ := ha i
    exact ⟨b,hk⟩
  choose b hb using hb
  have he : x = fun i => Support.point η (a i) := funext fun i => (ha i).choose_spec.1
  have hf : y = fun j => polarity g.2 (a (e.symm j)).val • Support.point η (b j) :=
    funext fun j => (hb j).1
  refine ⟨L.assemble a,R.assemble b,?_,?_,h.nodes_eq a b (fun i => ?_)⟩
  · rw [he,L.product_point]
  · rw [hf,(R.product η hA hu).map_smul_univ
      (fun j => polarity g.2 (a (e.symm j)).val) (fun j => Support.point η (b j)),
      R.product_point,polarity_assemble,Equiv.prod_comp e.symm (fun i => polarity g.2 (a i).val)]
  exact (congrArg (fun j => (nodes (a j).val).image (Cube.item g))
    (e.symm_apply_apply i).symm).trans (hb (e i)).2

theorem Atomic.paired {x : Space F u r X} {y : Space F u r Y}
    (h : Atomic η g x y) : Paired η g x y := by
  obtain ⟨a,b,rfl,rfl,he⟩ := h
  intro T U _ _ hp
  rw [map_smul,smul_eq_mul,hp a b he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
