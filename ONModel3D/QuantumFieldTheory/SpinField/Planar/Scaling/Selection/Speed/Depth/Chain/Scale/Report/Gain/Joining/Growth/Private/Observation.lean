module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Band

/-! The private word includes all fine descendants, even outside the central
box. Such outside cells supply the extra fine letters in the trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Recovery.Layer.Band.Tree (index_iff offset)
open Carrier.Balance (move_inside)

namespace Frame

variable (v : Frame e D U r) (b : U → B)

def cell (z : Site) (w : e.State) : Word D r × U :=
  (fun d => v.input w (child r z d),v.atom w z)

/-- At the terminal cut only the coarse output is disclosed. -/
def terminal (b : U → B) : Ports e.State where
  all z x y := v.cell z x = v.cell z y
  visible z x y := b (v.atom x z) = b (v.atom y z)
  kept z x y := b (v.atom x z) = b (v.atom y z)

theorem terminal_band {w a : ℕ} (ha : a ≤ N) :
    Band (v.terminal b) (Joining.Shield.coarse (b ∘ Prod.snd)) (v.history N)
      (Trace.window w 0) (Trace.window a 0) := by
  rw [Trace.window,Trace.window,Tier.move_zero,Tier.move_zero]
  exact ⟨fun x y hx z hz _ => hx z hz,
    fun x y hx z hz => hx z hz (Critical.Cut.box_subset ha (mem_sdiff.mp hz).1),
    fun x y hx z hz _ => hx z hz,fun x y hx z hz _ => hx z hz⟩

variable (s : List (Stage (Word D r × U)))

def known (j : ℕ) (t : Tile.Residue j R) (u : Draw.Task s.length R)
    (z : Site) (x y : e.State) : Prop :=
  b (v.atom x z) = b (v.atom y z) ∧
  (∀ j : Fin s.length, j < u.1 →
    History.grade s j (v.cell z x) = History.grade s j (v.cell z y)) ∧
  (Balance.Phase.address j (Balance.Phase.lift t + z) < Balance.Phase.address j (Balance.Phase.lift t + u.2.val) →
    History.grade s u.1 (v.cell z x) = History.grade s u.1 (v.cell z y))

def stage (j : ℕ) (t : Tile.Residue j R) (u : Draw.Task s.length R) : Ports e.State where
  all z x y := v.cell z x = v.cell z y
  visible := v.known b s j t u
  kept := v.known b s j t u

private theorem extra (h : combine N r ≤ n) {x y : e.State}
    (he : ∀ z ∉ box N, v.cell z x = v.cell z y) :
    (Tile.record h (v.joint n N x)).2 = (Tile.record h (v.joint n N y)).2 := by
  funext z
  have hi : index 0 r z.val ∉ box N := fun hin => (mem_sdiff.mp z.property).2 (index_iff.mp hin)
  have hx := congrFun (congrArg Prod.fst (he _ hi)) (offset r z.val)
  change v.input x (width r • index 0 r z.val + (z.val - width r • index 0 r z.val)) =
    v.input y (width r • index 0 r z.val + (z.val - width r • index 0 r z.val)) at hx
  rw [add_sub_cancel] at hx
  exact hx

theorem stage_band (h : combine (8*R) r ≤ 8*R') (K : Word D r → Law U)
    (j : ℕ) (t : Tile.Residue j R) (u : Draw.Task s.length R)
    (hn : n ≤ R) (hu : u.2.val ∈ box (3*R+2*n)) :
    Band (v.stage b s j t u)
      ((Tile.format h s b K (Tile.phase j R s.length)).ports j t u)
      (v.joint (8*R') (8*R)) (Trace.window 0 u.2.val) (Trace.window n u.2.val) := by
  have hc : Trace.window 0 u.2.val ⊆ box (8*R) := move_inside hu (by omega)
  have ha : Trace.window n u.2.val ⊆ box (8*R) := move_inside hu (by omega)
  refine ⟨fun x y hx z hz => ⟨fun _ => hx z hz,fun hn => (hn (hc hz)).elim⟩,
    fun x y hx z hz => hx z hz (ha (mem_sdiff.mp hz).1),
    fun x y hx z hz _ => hx z hz,?_⟩
  intro x y he z hz
  exact ⟨fun _ => he z hz,fun _ => v.extra h (fun i hi => he i fun hv => hi (ha hv))⟩

end Frame

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
