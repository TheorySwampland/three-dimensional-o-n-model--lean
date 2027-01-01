module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Access
import Mathlib.Tactic.Linarith

/-! Use the ordinary palette order for undisclosed pixels. A tile
already present in the short record supplies its own pins regardless
of its place in that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

variable (A : Scene.Arena g mask Z 0)

include A in
theorem in_box (hu : Z.use u)
    (he : dist Z.z ((g.mesh mask).center u) ≤ Z.outer + (g.mesh mask).radius u/30)
    (hj : i ∈ group L (source u.val) R) : allowed L ℓ 0 v R o i := by
  apply A.query (bottom (u := u) hj).le
  have hd := group_dist (N := 0) (ℓ := ℓ) hj
  rw [Nat.eq_zero_of_le_zero u.property.1] at hd
  refine (dist_triangle _ ((g.mesh mask).center u) _).trans (add_le_add he hd |>.trans ?_)
  have h := A.paid u hu
  have hh := (g.mesh mask).balls.positive u
  change 0 < (g.mesh mask).radius u at hh
  linarith only [A.slack,h,hh]

def spots (g : Scene L ℓ 0 v R o σ) (J : Evidence (L.State B U))
    (mask : Issue L n → Prop) (u : Query L n ℓ 0 v R o) :=
  addPins σ J (g.dossier 1 mask u)

include A in
theorem visit (ho : g.Order mask D) (hv : Visible g J F)
    (hu : Z.use u)
    (he : dist Z.z ((g.mesh mask).center u) ≤ Z.outer + (g.mesh mask).radius u/30) :
    Spot.Visit (spots g J mask) σ b Z D J F u := by
  refine ⟨access b J g 1 mask u,fun _ hx hy =>
    mem_union_left _ (Scene.previous ho hx hy),?_,?_⟩
  · intro j hj
    have hl := bottom (u := u) hj
    rcases j with p|z
    · exact .inl (hv.label _ (in_box A hu he hj))
    exact (Nat.succ_ne_zero _ hl).elim
  intro j hj
  rcases (stored ..).mp hj with h|⟨h,hp⟩
  · obtain ⟨hg,hk⟩ := (mem_filter.mp h).2
    let w : Query L s.length ℓ 0 v R o := ⟨j,in_box A hu he hg⟩
    have hb : g.Before mask u w.val :=
      ⟨.inr ⟨(mem_group.mp hg).1.symm,hk⟩,(group_dist hg).trans
        (le_add_of_nonneg_right (size_pos ..).le)⟩
    refine .inr ⟨w,hb.earlier ho ?_,rfl⟩
    have hl := bottom (u := u) hg
    rcases j with p|⟨z,a⟩
    · exact A.pixels _ _
    exact (Nat.succ_ne_zero _ hl).elim
  have hl := bottom (u := u) h
  rcases j with p|⟨z,a⟩
  · exact .inl (angles_add (hv.pinned p (in_box A hu he h) hp))
  exact (Nat.succ_ne_zero _ hl).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
