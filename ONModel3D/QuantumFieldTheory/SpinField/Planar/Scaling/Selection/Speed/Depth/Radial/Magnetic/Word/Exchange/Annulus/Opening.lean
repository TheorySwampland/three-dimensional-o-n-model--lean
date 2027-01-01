module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.District

/-! Build one opening for a thin ring and any observation outside the outer ring's central district. -/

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

namespace Annulus

structure Fits (m j d : ℕ) (p : Site) (t H : ℕ) (u : Site) : Prop where
  place : Position m j d p
  height : j^3 ≤ H
  limit : (H:ℝ) ≤ exp (budget m 1*(j:ℝ))
  depth : t+1 ≤ j
  count : (ring u H).card ≤ Entry.cost 1 j
  location : district m t u H ⊆ inner m j d p

namespace Fits

variable (h : Fits m j d p t H u) (hc : Meet.Mixing.Interior K)
include h hc

theorem single :
    Entry.Single K j c S (↑(district m t u H) \ ↑(district m t u (H/2))) (t,ring u H) := by
  exact ⟨h.depth,h.count,fun _ hx => h.place.window (Expense.Position.narrow
    (h.location (supports hc hx).1)),fun _ hx => supports hc hx⟩

theorem within : Entry.Single K j c S D (t,ring u H) :=
  (h.single hc).mono (fun _ hx => h.location hx.1) le_rfl

variable [Nonempty A]

theorem nested (hp : P.Uses ↑(district m t u (H/2)))
    (hs : Survey.Sensed K (j^B) j
      ((Entry.sample K (t,ring u H) (h.single hc).within).join P).prob) :
    Nested K j d p t H u P := by
  refine ⟨h.within hc,?_⟩
  intro J _ V hv
  have hb : j ≤ B*j := depth_le m
  refine ⟨Layout.window_le m 1 h.place.positive,h.height,h.depth.trans hb,h.limit,
    position h.place h.location,⟨P.privateLaw,V.privateLaw,?_,?_⟩,
    ⟨j,hb,?_⟩,⟨j,hb,hs⟩⟩
  · intro y z he
    exact hp _ _ fun i hi => he i (mem_box_norm.mpr ((Block.mem_move_box _ _ _).mp hi))
  · intro y z he
    exact hv _ _ fun i hi => he i fun hi' => hi (h.location
      ((Block.mem_move_box _ _ _).mpr (mem_box_norm.mp hi')))
  exact (h.single hc).bundle.sensed.widen (Entry.cost_le (N := 1) le_rfl h.place.large)

theorem point {y : ↥(box (extentBox m j))} (hy : y.val ∈ district m t u (H/2)) :
    Nested K j d p t H u (pointKernel A y) := by
  refine h.nested hc ((Expense.point_uses A y).mono (Set.singleton_subset_iff.mpr hy)) ?_
  exact Expense.point_sensed (h.single hc).bundle.sensed _
    ((Nat.add_le_add_left (one_le_pow₀ h.place.positive) _).trans h.place.spare)

theorem sample {r : Entry.Ring}
    (hr : Entry.Single K j c S ↑(district m t u (H/2)) r) :
    Nested K j d p t H u (Entry.sample K r hr.within) := by
  refine h.nested hc hr.uses ?_
  have hd : Disjoint (↑(district m t u H) \ ↑(district m t u (H/2)) : Set Site)
      (district m t u (H/2) : Set Site) :=
    Set.disjoint_left.mpr fun _ hy hz => hy.2 hz
  exact (((h.single hc).bundle.join hr.bundle hd).sensed.widen h.place.spare)

end Fits
end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
