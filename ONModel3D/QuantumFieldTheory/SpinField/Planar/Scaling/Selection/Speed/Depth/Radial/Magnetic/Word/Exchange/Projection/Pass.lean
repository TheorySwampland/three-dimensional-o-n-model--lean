module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
import Mathlib.Tactic.Positivity

/-! An inner thin ring and an outer physical ring satisfy the two transfer hypotheses. Their joined record lies within the original sparse budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox ring thickness)
open Expense (Position StateSpace)
open Layout (budget outer inner)
open Wedge (tolerance)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [Nonempty A]
    {m g j d t H k : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {p u x : Site}
    {P : Kernel (StateSpace A m j) I} {V : Kernel (StateSpace A m j) J}
    {Q : Model (StateSpace A m j)}
    {r s δ η M B E τ : ℝ}
local notation "S" => box (extentBox m j)
local notation "B₀" => budget m 1
local notation "R" => (t,ring u H)
local notation "O" => (Layout.outer m j d p : Set Site)
local notation "D" => (Layout.inner m j d p : Set Site)

namespace Nested
variable (h : Nested K j d p t H u P) (z : Position m j d p)
local notation "Y" => Entry.sample K R h.single.within

theorem charge (Q : Model (StateSpace A m j)) (o : Entry.Output A R) :
    0 < Q.charge Y o :=
  sum_pos (fun w _ => mul_pos (Q.positive w) (UniqueCFT.Report.Law.positive _ o)) univ_nonempty

include z in
theorem stable (hs : StableLaw K B₀ j k s (tolerance k) τ Q) :
    Q.Faithful Y k s (tolerance k) τ :=
  hs Position.budget_le (h.single.bundle.sensed.widen (Entry.cost_le (N := 1) le_rfl z.large))

theorem joined (hc : Meet.Mixing.Interior K)
    (hs : StableLaw K B₀ j k s (tolerance k) τ Q) :
    Q.Faithful ((Y).join (z.read hc)) k s (tolerance k) τ := by
  have hd : Disjoint D (O \ D) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  exact hs Position.budget_le
    ((h.single.bundle.join (z.annular hc).bundle hd).sensed.widen z.spare)

theorem outer_accurate (hc : Meet.Mixing.Interior K)
    (ht : Transferable K B₀ j k s δ τ Q) :
    Q.Accurate (z.read hc) Y (Expense.empty (StateSpace A m j)) k s δ τ :=
  ht (z.following hc h.single.bundle (Expense.empty_uses _))

theorem through (hc : Meet.Mixing.Interior K)
    (ht : Transferable K B₀ j k s δ τ Q) :
    Passage Q k s δ τ O (z.read hc) Y := by
  refine ⟨(z.packet hc).uses, (h.single.uses.mono (coe_subset.mpr Position.narrow)),
    z.charge hc Q,fun V hv => ?_⟩
  obtain ⟨a⟩ : Nonempty A := inferInstance
  exact ⟨a,ht (z.following hc h.single.bundle (reveal_outside a hv))⟩

end Nested

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
