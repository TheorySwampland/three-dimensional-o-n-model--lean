module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Cell.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas.Placement

/-! Split a fitted angular trial at the faces of a single rectangular hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Filter Matrix UniqueCFT.Entropy
open Light.Slab
open Average.Defect (Layout)
open Recovery.Plane.Defect.Cell (board faces tiles)
open Recovery.Plane.Balance.Heat.Board.Pillow (Active)
open Recovery.Plane.Pressure.Thermal.Joint (pairing)
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row)
open Angular (sectionAt matrixPeriod edgeNeighbourhood)
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

open Recovery.Plane.Balance.Heat.Board (Double)
open Recovery.Plane.Pressure.Thermal.Joint (Compatible)

section
variable {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] [DecidableEq P]
    {d : Double X} {e : Double Y} {n b k : ℕ} {B C : ℕ+}
    {γ : ∀ j, d.Cut j ≃ e.Cut j} {s t : Finset Bit}

/-- Transport the estimate to the cell enumeration of a concrete board. -/
theorem Side.placed_le_cell [eqX : DecidableEq X] [eqY : DecidableEq Y] (E : d.Site ⊕ e.Site ≃ Flat.Section B C)
    (h : Compatible d e (fun j z => z + Angular.sectionStep B C j) E γ)
    (q : P ≃ (Fin b → d.Ports n 1)) (q' : P ≃ (Fin b → e.Ports n 1))
    (he : ∀ z i, q' z i = (γ 1).arrowCongr (Equiv.refl (Angular.Bits n)) (q z i))
    (a : Sweep.Site) (hs : ∀ j ∈ s, j.2 < n) (ht : ∀ j ∈ t, j.2 < n)
    (hi : Set.InjOn (sectionAt (sectionAt (0 : Flat.Section B C) a))
      (↑(edgeNeighbourhood (s.image Prod.fst))))
    (ho : Set.InjOn (sectionAt (sectionAt (0 : Flat.Section B C) a)) (↑(t.image Prod.fst)))
    (r : Sweep.Site → d.Site)
    (hr : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst),
      E (.inl (r z)) = sectionAt (sectionAt (0 : Flat.Section B C) a) z)
    (hy : ∀ z ∈ t.image Prod.fst, ∀ x : d.Site,
      sectionAt (sectionAt (0 : Flat.Section B C) a) z ≠ E (.inl x))
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ)
    (hM : ‖M‖ ≤ 1) (hN : ‖N‖ ≤ 1) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ)
    (hL : 100*m < L) (hl : k+b+k+1 = 2*L) (w : Matrix P P ℝ) (hw : w.PosDef) :
    let V := panel (e.layer n) (Recovery.Plane.Balance.Heat.Board.Layer.link (Recovery.Plane.Balance.Heat.Board.Layer.legs n) (e.diagonal n)) b k q' w⁻¹
    let R : Plate.Probe n := ⟨s,M,hs,hM,false⟩
    ‖trial (Flat.layer n B C) (Side.placed a hs M) (Side.placed a ht N) p m L‖^2 ≤
      ‖Side.interior d n b k q w (fun u v => R.read (u ∘ r) (v ∘ r)) p m L‖ * ‖V * Vᵀ‖ := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _,
    show eqY = Classical.typeDecidableEq Y from Subsingleton.elim _ _]
  exact Side.placed_le E h q q' he a hs ht hi ho r hr hy M N hM hN p m L hL hl w hw
end

variable {g : Layout} {J s₀ C M m n : ℕ} {K : ℕ → ℝ} {r : ℝ}
    {B E : Finset Sweep.Site} {s t : Finset Bit}

theorem neighbourhood_mono {A B : Finset Sweep.Site} (h : A ⊆ B) :
    edgeNeighbourhood A ⊆ edgeNeighbourhood B := by
  have hs (j : Fin 2) : Angular.edgeStarts A j ⊆ Angular.edgeStarts B j :=
    Finset.union_subset_union h (Finset.image_mono _ h)
  intro z hz
  obtain ⟨j,hj,hz⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨j,hj,(Finset.union_subset_union (hs j)
    (Finset.image_mono _ (hs j))) hz⟩

namespace Aperture

abbrev Face (g : Layout) (n : ℕ) := Active g.d g.b n

def inside (g : Layout) (a c : ℕ+) (n : ℕ)
    (w : Matrix (Face g n) (Face g n) ℝ)
    (R : Plate.Probe n) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m : ℕ) :=
  Side.interior (board g.d a g.u c false) n g.b g.k (faces g.d a g.u c false g.b n)
    (w ⊗ₖ w) (fun u v => R.read (u ∘ Atlas.pick g a c) (v ∘ Atlas.pick g a c)) p m g.L

def outside (g : Layout) (a c : ℕ+) (n : ℕ)
    (w : Matrix (Face g n) (Face g n) ℝ) :=
  let D := board g.d a g.u c true
  panel (D.layer n) (Recovery.Plane.Balance.Heat.Board.Layer.link
    (Recovery.Plane.Balance.Heat.Board.Layer.legs n) (D.diagonal n))
    g.b g.k (faces g.d a g.u c true g.b n)
    (w ⊗ₖ w)⁻¹

private theorem geometry_length {k b gap L : ℕ} (h : gap = 2*k+1) (h' : b+gap = 2*L) :
    k+b+k+1 = 2*L := by omega

private theorem face_map (d a u c : ℕ+) (ℓ n : ℕ)
    (z : Active d ℓ n × Active d ℓ n) (i : Fin ℓ) :
    let γ := pairing (Recovery.Plane.Defect.Cell.split d a) (Recovery.Plane.Defect.Cell.split u c)
      (A := tiles false) (B := tiles true) (fun _ => Finset.mem_compl) 1
    faces d a u c true ℓ n z i =
      γ.arrowCongr (Equiv.refl (Angular.Bits n)) (faces d a u c false ℓ n z i) := by
  intro γ
  funext y
  obtain ⟨x,rfl⟩ := γ.surjective y
  change faces d a u c true ℓ n z i (γ x) =
    faces d a u c false ℓ n z i (γ.symm (γ x))
  rw [γ.symm_apply_apply]
  exact Recovery.Plane.Defect.Cell.faces_pair d a u c ℓ n z i x

set_option maxHeartbeats 1900000 in
/-- A single slit on the dyadic torus. The exterior word can occupy
the entire complementary set of sites. -/
theorem split (fit : g.Fits J K s₀ C M r m B E)
    (a c : ℕ+) (hs : ∀ j ∈ s, j.2 < n) (hsB : s.image Prod.fst ⊆ B)
    (ht : ∀ j ∈ t, j.2 < n)
    (hi : Set.InjOn (sectionAt (Atlas.point g a c)) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (ho : Set.InjOn (sectionAt (Atlas.point g a c)) (↑(t.image Prod.fst)))
    (hy : ∀ y ∈ t.image Prod.fst, ∀ x : (board g.d a g.u c false).Site,
      sectionAt (Atlas.point g a c) y ≠ Atlas.join g.d a g.u c (.inl x))
    (X : Matrix (Row s) (Row s) ℂ) (hX : ‖X‖ ≤ 1)
    (N : Matrix (Row t) (Row t) ℂ) (hN : ‖N‖ ≤ 1)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (w : Matrix (Face g n) (Face g n) ℝ) (hw : w.PosDef) :
    let V := outside g a c n w
    let R : Plate.Probe n := ⟨s,X,hs,hX,false⟩
    ‖trial (Flat.layer n (g.d+a) (g.u+c))
      (matrixPeriod (sectionAt (Atlas.point g a c)) hs X)
      (matrixPeriod (sectionAt (Atlas.point g a c)) ht N) p m g.L‖^2 ≤
      ‖inside g a c n w R p m‖ * ‖V * Vᵀ‖ := by
  have hl := geometry_length fit.gap_odd fit.time_split
  have hθ := Side.placed_le_cell
    (γ := pairing (Recovery.Plane.Defect.Cell.split g.d a)
      (Recovery.Plane.Defect.Cell.split g.u c)
      (A := tiles false) (B := tiles true) (fun _ => Finset.mem_compl))
    (d := board g.d a g.u c false) (e := board g.d a g.u c true)
    (P := Face g n × Face g n) (n := n) (k := g.k) (b := g.b)
    (s := s) (t := t) (B := g.d+a) (C := g.u+c)
    (Atlas.join g.d a g.u c) (Atlas.joint g.d a g.u c)
    (faces g.d a g.u c false g.b n) (faces g.d a g.u c true g.b n)
    (face_map g.d a g.u c g.b n) g.shift hs ht hi ho (Atlas.pick g a c)
    (fun z hz => Atlas.place fit a c z (neighbourhood_mono hsB hz))
    hy X N hX hN p m g.L fit.depth_room hl (w ⊗ₖ w) (hw.kronecker hw)
  exact hθ

end Aperture

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
