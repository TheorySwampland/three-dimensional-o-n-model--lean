module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Frames

/-! Reassemble translated subpanels by the unique assignment of each leaf to its containing slot. -/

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


open Stress.Fixed.Construction.Mesh.Root (embed)
variable {A : Layout F v u k} {s₀ : Fin k → Site} {Y : Fin k → Finset Site}
    {B : ∀ i, Layout F q v (Y i).card} {c₀ : Fin k → ℝ}
    {d : ℝ} {X : Finset Site} {C : Layout F q u X.card}
    {J : Type} [Fintype J]


def UnionOf (s₀ : Fin k → Site) (Y : Fin k → Finset Site) (X : Finset Site) :=
  ∀ z, z ∈ X ↔ ∃ i w, w ∈ Y i ∧ s₀ i + w = z

variable (h : Frames (Y := Y) A B s₀ c₀ d) (hd : 0 < d) (hq : 0 < q)
    (he : UnionOf s₀ Y X)

def numbering : (Σ i, ↥(Y i)) ≃ ↥X :=
  Equiv.ofBijective (fun z => ⟨_,(he _).mpr ⟨z.1,z.2.val,z.2.property,rfl⟩⟩) (by
    constructor
    · rintro ⟨i,w⟩ ⟨j,z⟩ h'
      have hi := h.unique hd hq w.property z.property (congrArg Subtype.val h')
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext (add_left_cancel (congrArg Subtype.val h')))
    rintro ⟨x,hx⟩
    obtain ⟨i,w,hw,rfl⟩ := (he _).mp hx
    exact ⟨⟨i,⟨w,hw⟩⟩,rfl⟩)

theorem numbered (i : Fin k) (w : ↥(Y i)) :
    (numbering h hd hq he ⟨i,w⟩).val = s₀ i + w.val := rfl

theorem match_frames (hc : OnGrid X C d) (i : Fin k) (j : Fin (Y i).card) :
    compose (frameAt A i) (frameAt (B i) j) =
      frameAt C (indexSlots (numbering h hd hq he) ⟨i,j⟩) := by
  let z : ↥X := numbering h hd hq he ⟨i,(Y i).equivFin.symm j⟩
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change A.center i + (A.scale i).val • (B i).center j = C.center (X.equivFin z)
    rw [h.center,(h.subgrid i).center,smul_smul,h.scale,hc.center,Equiv.symm_apply_apply,
      show z.val = s₀ i + ((Y i).equivFin.symm j).val from rfl,map_add,smul_add]
  change (A.scale i).val * ((B i).scale j).val = (C.scale _).val
  rw [(h.subgrid i).scale,hc.scale,h.scale]

def shiftedWord (he : UnionOf s₀ Y X) (z : ↥X → J) (i : Fin k) (w : ↥(Y i)) :=
  z ⟨s₀ i + w.val,(he _).mpr ⟨i,_,w.property,rfl⟩⟩

include h hd hq in
theorem tiled (hc : OnGrid X C d) (p : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (hA : 1 ≤ F.protect) (h' : q < 1/2) (hv : v < 1/2) (ho : Exterior F u O)
    (U : Values n (J → Mass F q)) (f : ∀ i, (↥(Y i) → J) → Jet ℂ n) :
    pair (P O) (multiply n (A.product η hA hv) (fun i => panel η hA h' U (B i) (f i))) =
      pair (P O) (panel η hA h' U C (fun z : ↥X → J => ∏ i, f i (shiftedWord he z i))) :=
  panel_chain (numbering h hd hq he) A B C (match_frames h hd hq he hc)
    p hr hA h' hv ho U f


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
