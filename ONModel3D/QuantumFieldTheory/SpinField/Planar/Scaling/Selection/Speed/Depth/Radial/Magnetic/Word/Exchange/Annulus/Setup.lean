module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Self

/-! A thin reading sits inside the central domain of a common outer ring. It predicts its source both on itself and against every external observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Survey (extentBox thickness shell Index stop ring)
open Layout (budget diameter inner outer)
open Expense (Position pointKernel)
open Recovery.Layer.Band.Tree (extent combine)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m g j d t H : ℕ} {K : Channel (width m) A}
    {p u x : Site} {a a' : Signal.Mark} {ρ : Spacing}
    {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "c" => Entry.cost 1 j
local notation "D" => (inner m j d p : Set Site)

structure Nested (K : Channel (width m) A) (j d : ℕ) (p : Site) (t H : ℕ) (u : Site)
    (P : Kernel (↥(box (extentBox m j)) → A) I) : Prop where
  single : Entry.Single K j (Entry.cost 1 j) (box (extentBox m j))
    ↑(inner m j d p) (t,ring u H)
  opening : ∀ {J : Type} [Fintype J] {V : Kernel (↥(box (extentBox m j)) → A) J},
    V.Uses (inner m j d p : Set Site)ᶜ →
      Opening K (budget m 1) j t H u single.within P V

namespace Nested

variable (h : Nested K j d p t H u P)

theorem self : Opening K B j t H u h.single.within P (Expense.empty (Expense.StateSpace A m j)) :=
  h.opening (Expense.empty_uses _)

theorem test (z : Position m j d p) (hc : Meet.Mixing.Interior K) :
    Opening K B j t H u h.single.within P (z.read hc) :=
  h.opening ((z.annular hc).uses.mono fun _ hx => hx.2)

end Nested

def centerAt (m g H : ℕ) (a : Signal.Mark) : Site := ancestor m (stop m g H a.2.1+1) a.1

structure Raised (K : Channel (width m) A) (g j : ℕ) (ρ : Spacing)
    (a a' : Signal.Mark) : Prop where
  place : Position m (j+1) (diameter ρ a') a'.1
  letter : Entry.Single K (j+1) (Entry.cost 1 (j+1)) (box (extentBox m (j+1)))
    {y | ‖y-a'.1‖ ≤ 4*(width m:ℝ)} (0,{a.1})
  fine : Nested K (j+1) (diameter ρ a') a'.1
    (stop m g (thickness 4 (j+1)) a'.2.1) (thickness 4 (j+1))
    (centerAt m g (thickness 4 (j+1)) a') (pointKernel A ⟨a'.1,place.point⟩)
  coarse : Nested K (j+1) (diameter ρ a') a'.1
    (stop m g (thickness 4 j) a.2.1+1) (thickness 4 j)
    (centerAt m g (thickness 4 j) a) (Entry.sample K (0,{a.1}) letter.within)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
