module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Grid
import Mathlib.Tactic.Linarith

/-! Moving the closed collar inward preserves an exterior bracket.
A countable collection of grid coordinates can meet its moving faces
only at countably many parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Set
open Recovery.Plane.Contact (closure_squareUnion_subset)
open Recovery.Plane.Hole.Rectangle (coord)
open Scaling.Equator.Loop.Time.Lower.Contact (squareUnion_open)

variable {K E : Set ℂ} (g : Collar K E)

theorem Collar.exterior_bracket {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) :
    closure (g.D t) ⊆ g.D u ∧ g.B u ⊆ interior (g.B t) ∧
      closure (g.D t \ g.B t) ⊆ g.D u \ g.B u := by
  have hD : closure (g.D t) ⊆ g.D u := closure_squareUnion_subset _
    (mul_lt_mul_of_pos_right (by linarith only [clip_lt ht htu]) g.positive)
  have hB : g.B u ⊆ interior (g.B t) :=
    (closure_squareUnion_subset _ (g.bufferRadius_lt ht htu)).trans
      (interior_maximal subset_closure (squareUnion_open _ _))
  refine ⟨hD,hB,?_⟩
  have hc : closure (g.D t \ g.B t) ⊆ closure (g.D t) ∩ (interior (g.B t))ᶜ := by
    apply closure_minimal _ (isClosed_closure.inter isOpen_interior.isClosed_compl)
    intro z hz
    exact ⟨subset_closure hz.1,fun hi => hz.2 (interior_subset hi)⟩
  intro z hz
  exact ⟨hD (hc hz).1,fun hb => (hc hz).2 (hB hb)⟩

def Collar.faceCoord (z : ℂ) (j : Fin 2) (upper : Bool) (t : ℝ) : ℝ :=
  coord z j + if upper then g.bufferRadius t else -g.bufferRadius t

theorem Collar.faceCoord_moves (z : ℂ) (j : Fin 2) {t u : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) :
    g.faceCoord z j false t < g.faceCoord z j false u ∧
      g.faceCoord z j true u < g.faceCoord z j true t := by
  have h := g.bufferRadius_lt ht htu
  constructor
  · change coord z j + -g.bufferRadius t < coord z j + -g.bufferRadius u
    linarith only [h]
  · change coord z j + g.bufferRadius u < coord z j + g.bufferRadius t
    linarith only [h]

private theorem Collar.faceCoord_injOn (z : ℂ) (j : Fin 2) (b : Bool) :
    InjOn (g.faceCoord z j b) (Ioo (0:ℝ) 1) := by
  have hne {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) :
      g.faceCoord z j b t ≠ g.faceCoord z j b u := by
    cases b
    · exact (g.faceCoord_moves z j ht htu).1.ne
    · exact (g.faceCoord_moves z j ht htu).2.ne'
  intro t ht u hu he
  rcases lt_trichotomy t u with h|h|h
  · exact (hne ht h he).elim
  · exact h
  · exact (hne hu h he.symm).elim

def Collar.aligned (L : Set ℝ) : Set ℝ :=
  ⋃ z : ↥g.centers, ⋃ j : Fin 2, ⋃ b : Bool,
    {t ∈ Ioo (0:ℝ) 1 | g.faceCoord z.val j b t ∈ L}

theorem Collar.aligned_countable {L : Set ℝ} (hL : L.Countable) : (g.aligned L).Countable := by
  apply countable_iUnion
  intro z
  apply countable_iUnion
  intro j
  apply countable_iUnion
  intro b
  exact (show MapsTo (g.faceCoord z.val j b)
    {t ∈ Ioo (0:ℝ) 1 | g.faceCoord z.val j b t ∈ L} L from fun _ h => h.2).countable_of_injOn
    (fun _ ha _ hb he => g.faceCoord_injOn z.val j b ha.1 hb.1 he) hL

theorem Collar.faceCoord_notMem {L : Set ℝ} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : t ∉ g.aligned L) {z : ℂ} (hz : z ∈ g.centers) (j : Fin 2) (b : Bool) :
    g.faceCoord z j b t ∉ L := by
  intro h
  exact ha (mem_iUnion.mpr ⟨⟨z,hz⟩,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨b,ht,h⟩⟩⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
