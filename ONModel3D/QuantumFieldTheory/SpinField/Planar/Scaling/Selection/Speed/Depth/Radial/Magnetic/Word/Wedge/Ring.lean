module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control

/-! The observed report and the one at any radius at least sixteen times smaller use the same sensor, origin and two physical walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Critical hiding halfTurn
open Finset Reference TreeJet WordJet PowerSeries Expense
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Survey (thickness extentBox)
open Layout (smallBox budget outer)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j d b t r L k n : ℕ} {K : Channel (width m) A} {p : Site}
    {β : Group3 →* Equiv.Perm A} {e : Group3 → Equiv.Perm I}
    {ν : State} {M N Z γ δ η ε : ℝ}
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
local notation "W" => StateSpace A m j
variable {P : TreeJet.Kernel (Expense.StateSpace A m j) I}
    {V : TreeJet.Kernel (Expense.StateSpace A m j) J} {Q : TreeJet.Model (Expense.StateSpace A m j)}
    {f : Fin 2 → I → Direction} {hc : Meet.Mixing.Interior K}
    {w : Expense.Price ν m ε} {h : Expense.Position m j d p} {u : Expense.Position m j r p}
local notation "O" => Expense.Report A m j d p
local notation "U" => Expense.Report A m j r p
local notation "T" => h.read hc
local notation "Y" => u.read hc

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

set_option maxHeartbeats 1600000 in
omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem faithful (h : Expense.Position m j d p) (hc : Meet.Mixing.Interior K)
    (hs : TreeJet.StableLaw K (Layout.budget m 1) j k γ (tolerance k) η Q) :
    Q.Faithful (h.read hc) k γ (tolerance k) η :=
  hs Position.budget_le ((h.annular hc).bundle.sensed.widen (Entry.cost_le (N := 1) le_rfl h.large))

set_option maxHeartbeats 1600000 in
theorem ring {α : ℝ} (a : Expense.Stage w hc β j k L γ η Q) (h : Expense.Position m j d p)
    (u : Expense.Position m j r p) (hs : 16*r ≤ d)
    (hU : Single.Uniform ν α N) (hm : TreeJet.Forward ν M) :
    ∃ H, Mode Q (h.read hc) (u.read hc) (action β (Layout.report m j r p).2) H
      (M*N*Single.price ν α (r*width L) (height L d)) := by
  obtain ⟨P₀,hP,hq⟩ := Expense.Stage.sensor a
  let z := center 0 L p
  have h₁ : 1 ≤ r*width L := Nat.mul_pos (by have := u.room.minimum; omega) (Block.width_pos _)
  have h₂ : r*width L ≤ height L d := Nat.mul_le_mul_right _ (by omega : r ≤ d/16)
  have h₃ : (h.read hc).Uses (Layout.inner m j d p : Set Site)ᶜ :=
    (h.annular hc).uses.mono fun _ hx => hx.2
  have h₄ : Disjoint (outer m j r p : Set Site) (Layout.inner m j d p : Set Site)ᶜ :=
    disjoint_compl_right.mono_left (Finset.coe_subset.mpr (h.nested u (by omega)))
  have hi : (u.read hc).Housed P₀ z (r*width L) := by
    intro f σ τ hστ
    apply (u.packet hc).uses.value P₀ (u.tile L) f
    intro y hy
    apply hστ
    rw [Finset.mem_coe,mem_box_norm,← sub_eq_neg_add]
    exact (Block.mem_move_box _ _ _).mp hy
  refine ⟨projection ν Q P₀ (h.read hc) z,Wedge.physical w.growth.free hU hm hq h₁ h₂
    (u.packet hc).uses h₃ h₄ hi (h₃.obs P₀ (h.hidden L)) (h.charge hc Q) hP ?_⟩
  exact fun _ hg => sample_action a.respects hg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
