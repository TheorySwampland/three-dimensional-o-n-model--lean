module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background

/-! Disjoint nested placements are interchangeable inside every exterior test when the leaf frames agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {m : Fin k → ℕ} {t : ℕ} {O : Family}



theorem normal_scalar (p : Full.Chart η P R)
    {f g : (Fin k → Mass F q) → Mass F u}
    (hf : Normal f) (hg : Normal g)
    (h : ∀ w : Fin k → Flow.Slot.Local F q,
      Full.testAt (P O) (f (point η ∘ w)) = Full.testAt (P O) (g (point η ∘ w)))
    (y : Fin k → Mass F q) : scalar (P O) (f y) = scalar (P O) (g y) := by
  have hi (i : Index n) : Initial.Tested (P O i) := p.normal O i
  choose T hT using hi
  have he : P O = tap T := funext fun i => ContinuousLinearMap.ext (hT i)
  rw [he] at h ⊢
  exact hf.scalar_eq η hg h y

theorem unit_act : act Network.Flow.Frame.unit = id := by
  funext x
  rw [act,Network.Flow.Frame.unit,scale_one]
  cases x <;> simp [Placement.shift]

variable (e : (Σ i, Fin (m i)) ≃ Fin t)
    (A : Layout F v u k) (B : ∀ i, Layout F q v (m i)) (C : Layout F q u t)
    (hc : ∀ i j, compose (frameAt A i) (frameAt (B i) j) = frameAt C (e ⟨i,j⟩))

include hc in
theorem regroup_nodes (w : Fin t → Flow.Slot.Local F q) :
    nodes (A.assemble (fun i => (B i).assemble (fun j => w (e ⟨i,j⟩)))).val =
      nodes (C.assemble w).val := by
  have hh (i : Fin k) (x : Fin (m i) → Flow.Slot.Local F q) (z : Item) :
      z ∈ (nodes ((B i).assemble x).val).image (act Network.Flow.Frame.unit ∘ act (frameAt A i)) ↔
        ∃ j a, a ∈ nodes (x j).val ∧ act (frameAt C (e ⟨i,j⟩)) a = z := by
    rw [unit_act,Function.id_comp,mem_image]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨j,a,ha,rfl⟩ := (slot_nodes _ _ _).mp hb
      exact ⟨j,a,ha,by rw [act_compose,hc]⟩
    rintro ⟨j,a,ha,rfl⟩
    exact ⟨_,(slot_nodes _ _ _).mpr ⟨j,a,ha,rfl⟩,by rw [act_compose,hc]⟩
  simpa only [unit_act,image_id] using node_chain e A C Network.Flow.Frame.unit
    (fun i => (B i).assemble) hh w

variable (p : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (hA : 1 ≤ F.protect) (hq : q < 1/2) (hv : v < 1/2) (ho : Exterior F u O)

include hc p hr ho in
theorem regroup (W : Fin t → Values n (Mass F q)) :
    pair (P O) (multiply n (A.product η hA hv)
      (fun i => multiply n ((B i).product η hA hq) (fun j => W (e ⟨i,j⟩)))) =
    pair (P O) (multiply n (C.product η hA hq) W) := by
  let f := A.product η hA hv
  let g (i) := (B i).product η hA hq
  refine fusion e f (fun i => g i) _ _ _ W (fun x => ?_)
  refine normal_scalar p ((product_normal A η hA hv).chain e
    (fun i => product_normal (B i) η hA hq)) (product_normal C η hA hq) (fun w => ?_) x
  simp only [Function.comp_def,Layout.product_point,p.point_eq]
  refine hr Network.Flow.Frame.unit _ _ (ho.join hA _) (ho.join hA _) ?_
  rw [unit_act,image_id,Mark.Tree.nodes_join,Mark.Tree.nodes_join,regroup_nodes e A B C hc]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
