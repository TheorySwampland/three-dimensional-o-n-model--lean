module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Lens
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Nodes

/-! Expose a packed family by matching the physical positions of every leaf. -/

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


open Flow.Slot (point)
open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (Invariant act compose)
open Mark.Tree (nodes)

variable {η : Wide} {D : Finset Site} {r : ℕ}
    (e : (Σ i : Fin (k+1), Fin (sizes D.card i)) ≃ Fin r)
    (P : Layout F q q (k+1)) (G : Layout F q q D.card) (Q : Layout F q q r)
    (τ : Sphere)

structure AlignHead (e : (Σ i : Fin (k+1), Fin (sizes D.card i)) ≃ Fin r)
    (P : Layout F q q (k+1)) (G : Layout F q q D.card) (Q : Layout F q q r)
    (τ : Sphere) : Prop where
  head : ∀ j : Fin D.card, compose τ (compose (frameAt P 0) (frameAt G j)) =
    frameAt Q (e ⟨0,j⟩)
  tail : ∀ i : Fin k, compose τ (frameAt P i.succ) =
    frameAt Q (e ⟨i.succ,(0 : Fin 1)⟩)

theorem AlignHead.atom (h : AlignHead (D := D) e P G Q τ)
    (w : Fin r → Flow.Slot.Local F q) :
    (nodes (P.assemble (fun i => gather (D := D) G.assemble i
      (fun j => w (e ⟨i,j⟩)))).val).image (act τ) = nodes (Q.assemble w).val := by
  refine node_chain e P Q τ (gather (D := D) G.assemble) ?_ w
  intro i x z
  cases i using Fin.cases with
  | zero =>
    change z ∈ (nodes (G.assemble x).val).image _ ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨j,m,hm,rfl⟩ := (slot_nodes G x _).mp hu
      exact ⟨j,m,hm,by rw [Function.comp_apply,act_compose (frameAt P 0),act_compose,h.head j]⟩
    rintro ⟨j,m,hm,rfl⟩
    refine ⟨_,(slot_nodes G x _).mpr ⟨j,m,hm,rfl⟩,?_⟩
    rw [Function.comp_apply,act_compose (frameAt P 0),act_compose,h.head j]
  | succ i =>
    change z ∈ (nodes (x (0 : Fin 1)).val).image _ ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨m,hm,rfl⟩
      exact ⟨(0 : Fin 1),m,hm,by rw [Function.comp_apply,act_compose,h.tail]⟩
    rintro ⟨j,m,hm,rfl⟩
    have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst j
    exact ⟨m,hm,by rw [Function.comp_apply,act_compose,h.tail]⟩


theorem AlignHead.readout (h : AlignHead (D := D) e P G Q τ)
    {R : Family → Jet ℂ n} {t : Values n (Table.Map (Flow.Slot.Local F q))}
    (hr : Initial.Place.Invariant F R) (ht : Reflects η t R)
    (hA : 1 ≤ F.protect) (hq : q < 1/2) (x : Fin r → Mass F q) :
    scalar (tap t) (P.product η hA hq (fun i => gather (D := D) (G.product η hA hq) i
      (fun j => x (e ⟨i,j⟩)))) = scalar (tap t) (Q.product η hA hq x) := by
  have hg := normal_gather (D := D) (k := k) (product_normal G η hA hq)
  refine ((product_normal P η hA hq).chain e hg).scalar_eq η
    (product_normal Q η hA hq) (fun w => ?_) x
  let y (i : Fin (k+1)) := gather (D := D) G.assemble i (fun j => w (e ⟨i,j⟩))
  have he (i : Fin (k+1)) : gather (D := D) (G.product η hA hq) i
      (fun j => point η (w (e ⟨i,j⟩))) = point η (y i) := by
    cases i using Fin.cases with
    | zero => exact G.product_point η hA hq (fun j => w (e ⟨0,j⟩))
    | succ i => rfl
  simp only [Function.comp_apply,he]
  rw [P.product_point,Function.comp_def,Q.product_point]
  exact ht.compare hr τ (AlignHead.atom e P G Q τ h w)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
