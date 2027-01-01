module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Join
import Mathlib.Tactic.Linarith

/-! Sparse testing of an ordered pair of physical rings. The number of possible joint observations plays no role. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection

open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox ring thickness)
open Expense (Position StateSpace)
open Layout (budget outer inner)
open Wedge (tolerance Matches)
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

variable {v : Site} {z : Position m j d p} {z' : Position m j d v}
    {q : Bounds k} {F G : (StateSpace A m j) → Direction}
local notation "O'" => (Layout.outer m j d v : Set Site)

theorem joint (z : Position m j d p) (z' : Position m j d v)
    (hc : Meet.Mixing.Interior K)
    (h : StableLaw K B₀ j k r (tolerance k) τ Q) (hd : Disjoint O O') :
    Q.Faithful ((z.read hc).join (z'.read hc)) k r (tolerance k) τ :=
  h Position.budget_le (((z.packet hc).bundle.join (z'.packet hc).bundle hd).sensed.widen z.spare)

theorem link (z : Position m j d p) (z' : Position m j d v) (hc : Meet.Mixing.Interior K)
    (h : StableLaw K B₀ j k q.r (tolerance k) q.τ Q)
    (h' : StableLaw K B₀ j k q.s (tolerance k) q.τ Q)
    (hd : Disjoint O O')
    (he : testNorm k q.r (Q.law (F*G)-1) ≤ q.E/2) :
    Link q Q (z.read hc) (z'.read hc) O O' F G :=
  ⟨hd,joint z z' hc h hd,joint z z' hc h' hd,joint z' z hc h' hd.symm,he⟩

theorem disjoint (z : Position m j d p) (z' : Position m j d v)
    (hs : (d:ℝ) < ‖v-p‖) : Disjoint O O' := by
  refine Set.disjoint_left.mpr fun y hy hv => hs.not_ge ?_
  have htri := dist_triangle v y p
  simp only [dist_eq_norm] at htri
  have he := htri.trans (add_le_add
    (by rw [norm_sub_rev]; exact z'.room.limit hv : ‖v-y‖ ≤ (d:ℝ)/2)
    (z.room.limit hy))
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection
end
