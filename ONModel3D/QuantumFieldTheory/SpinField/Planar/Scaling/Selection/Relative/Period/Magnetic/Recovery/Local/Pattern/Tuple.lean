module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Strip


/-! Express each chamber assembly as one common dilation of the same ordinary word at the physical lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)

open Echo (raised Atom)
open Chamber (site)
open Initial.Place (compose)
open Flow.Slot (scale)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Current.Multiple (norm_le_radius)

variable {A : Type} {I : Finset Site} {i : Site}
    (B₀ : Chamber F u I i) (hqu : q ≤ u)
    (x : Fin I.card → Flow.Slot.Local F q)
    (Y : Fin I.card → Values n (Mass F u))

def points {I : Finset Site} (x : Fin I.card → Flow.Slot.Local F q) :=
  stack fun j => place (site I j) ⟨1,one_pos⟩ (x j).val

theorem place_stack (c : Point 2) (a : Spacing) (w : Fin k → Family) :
    place c a (stack w) = stack (fun j => place c a (w j)) := by
  induction k with
  | zero => exact Total.vacant c a
  | succ k ih => rw [stack,Word.place_join,stack,ih]

theorem compose_place (p d : Sphere) (w : Family) :
    place p.1 p.2 (place d.1 d.2 w) = place (compose p d).1 (compose p d).2 w := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  exact Seed.act_compose p d (w.2 i)

theorem from_points :
    place 0 B₀.zoom (points (I := I) x) =
      ((B₀.layout hu).assemble (raised hqu x)).val := by
  rw [points,place_stack]
  refine congrArg stack (funext fun j => ?_)
  rw [compose_place (0,B₀.zoom) (site I j,⟨1,one_pos⟩)]
  have he : compose (0,B₀.zoom) (site I j,⟨1,one_pos⟩) =
      (B₀.zoom.val • site I j,B₀.zoom) := by
    apply Prod.ext
    · exact zero_add _
    exact Subtype.ext (mul_one _)
  rw [he]
  rfl

theorem plain (hx : Simple x) : Plain (points (I := I) x) :=
  Word.plain_stack (w := fun j => place (site I j) ⟨1,one_pos⟩ (x j).val)
    (fun j => Word.plain_place (hx j) _ _)

include hu hqu in
theorem packed_valid :
    Valid F (place 0 B₀.zoom (points (I := I) x)) := by
  rw [from_points hu B₀ hqu x]
  exact ⟨((B₀.layout hu).assemble (raised hqu x)).property.1,
    ((B₀.layout hu).assemble (raised hqu x)).property.2.1⟩

include hu hqu B₀ in
theorem valid : Valid F (points (I := I) x) := by
  have hv := packed_valid hu B₀ hqu x
  let d := Mark.undo (0,B₀.zoom)
  obtain ⟨j,hj⟩ := B₀.period
  have hd : d.2.val = F.period^(-j) := by rw [zpow_neg,← hj]; rfl
  have he : place d.1 d.2 (place 0 B₀.zoom (points (I := I) x)) = points (I := I) x := by
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    exact Initial.Place.undo_act _ _
  rw [← he]
  exact ⟨Placement.legal_place _ _ hv.1,Placement.tuned_place _ _ hd hv.2⟩

include r hu hqu in
theorem packed_high :
    H (points (I := I) x) = H ((B₀.layout hu).assemble (raised hqu x)).val := by
  rw [← from_points hu B₀ hqu x]
  exact r.high (0,B₀.zoom) _ _ (valid hu B₀ hqu x) (packed_valid hu B₀ hqu x)
    (Initial.Place.nodes _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
