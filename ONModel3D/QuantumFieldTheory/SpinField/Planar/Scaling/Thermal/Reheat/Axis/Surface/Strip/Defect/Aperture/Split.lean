module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Aperture

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Aperture
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas.Placement

/-! Cut one rectangular hole in a fitted thermal trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality (trial panel neighbourhood_mono)
open Equator.Loop.Time.Lower.Duality.Side (placed)
open Equator.Loop.Time.Lower.Duality.Aperture (Face geometry_length face_map)
open Equator.Loop.Time.Lower
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

set_option synthInstance.maxSize 1024

open Filter Matrix UniqueCFT.Entropy
open Average.Defect (Layout)
open Planar.Recovery.Plane.Defect.Cell (board faces tiles)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active)
open Planar.Recovery.Plane.Pressure.Thermal.Joint (pairing)
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Row)
open Equator.Loop.Time.Light.Slab.Angular (sectionAt matrixPeriod edgeNeighbourhood)
open scoped Classical Kronecker Matrix.Norms.L2Operator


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
    let V := panel (Strip.Board.Double.layer β e n) (Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β e n)) b k q' w⁻¹
    let R : Plate.Probe n := ⟨s,M,hs,hM,false⟩
    ‖trial (Strip.Flat.layer β n B C) (placed a hs M) (placed a ht N) p m L‖^2 ≤
      ‖Side.interior β d n b k q w (fun u v => Strip.Plate.read β R (u ∘ r) (v ∘ r)) p m L‖ * ‖V * Vᵀ‖ := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _,
    show eqY = Classical.typeDecidableEq Y from Subsingleton.elim _ _]
  exact Side.placed_le β E h q q' he a hs ht hi ho r hr hy M N hM hN p m L hL hl w hw
end

variable {g : Layout} {J s₀ C M m n : ℕ} {K : ℕ → ℝ} {r : ℝ}
    {B E : Finset Sweep.Site} {s t : Finset Bit}

namespace Aperture

def inside (g : Layout) (a c : ℕ+) (n : ℕ)
    (w : Matrix (Face g n) (Face g n) ℝ)
    (R : Plate.Probe n) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m : ℕ) :=
  Side.interior β (board g.d a g.u c false) n g.b g.k (faces g.d a g.u c false g.b n)
    (w ⊗ₖ w) (fun u v => Strip.Plate.read β R (u ∘ Duality.Atlas.pick g a c) (v ∘ Duality.Atlas.pick g a c)) p m g.L

def outside (g : Layout) (a c : ℕ+) (n : ℕ)
    (w : Matrix (Face g n) (Face g n) ℝ) :=
  let D := board g.d a g.u c true
  panel (Strip.Board.Double.layer β D n) (Layer.link
    (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β D n))
    g.b g.k (faces g.d a g.u c true g.b n)
    (w ⊗ₖ w)⁻¹

set_option maxHeartbeats 1900000 in
/-- A single slit on the dyadic torus. The exterior word can occupy
the entire complementary set of sites. -/
theorem split (fit : g.Fits J K s₀ C M r m B E)
    (a c : ℕ+) (hs : ∀ j ∈ s, j.2 < n) (hsB : s.image Prod.fst ⊆ B)
    (ht : ∀ j ∈ t, j.2 < n)
    (hi : Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(edgeNeighbourhood (s.image Prod.fst))))
    (ho : Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(t.image Prod.fst)))
    (hy : ∀ y ∈ t.image Prod.fst, ∀ x : (board g.d a g.u c false).Site,
      sectionAt (Duality.Atlas.point g a c) y ≠ Duality.Atlas.join g.d a g.u c (.inl x))
    (X : Matrix (Row s) (Row s) ℂ) (hX : ‖X‖ ≤ 1)
    (N : Matrix (Row t) (Row t) ℂ) (hN : ‖N‖ ≤ 1)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (w : Matrix (Face g n) (Face g n) ℝ) (hw : w.PosDef) :
    let V := outside β g a c n w
    let R : Plate.Probe n := ⟨s,X,hs,hX,false⟩
    ‖trial (Strip.Flat.layer β n (g.d+a) (g.u+c))
      (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) hs X)
      (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) ht N) p m g.L‖^2 ≤
      ‖inside β g a c n w R p m‖ * ‖V * Vᵀ‖ := by
  have hl := geometry_length fit.gap_odd fit.time_split
  have hθ := Side.placed_le_cell β
    (γ := pairing (Planar.Recovery.Plane.Defect.Cell.split g.d a)
      (Planar.Recovery.Plane.Defect.Cell.split g.u c)
      (A := tiles false) (B := tiles true) (fun _ => Finset.mem_compl))
    (d := board g.d a g.u c false) (e := board g.d a g.u c true)
    (P := Face g n × Face g n) (n := n) (k := g.k) (b := g.b)
    (s := s) (t := t) (B := g.d+a) (C := g.u+c)
    (Duality.Atlas.join g.d a g.u c) (Duality.Atlas.joint g.d a g.u c)
    (faces g.d a g.u c false g.b n) (faces g.d a g.u c true g.b n)
    (face_map g.d a g.u c g.b n) g.shift hs ht hi ho (Duality.Atlas.pick g a c)
    (fun z hz => Duality.Atlas.place fit a c z (neighbourhood_mono hsB hz))
    hy X N hX hN p m g.L fit.depth_room hl (w ⊗ₖ w) (hw.kronecker hw)
  exact hθ

end Aperture


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
