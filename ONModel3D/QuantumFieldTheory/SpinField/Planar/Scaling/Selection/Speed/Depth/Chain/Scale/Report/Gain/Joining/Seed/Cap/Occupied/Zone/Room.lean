module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Measure.Hold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Disjoint live components have room for a complete point replacement at the next radius. The old occupied graph is kept at its current, smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone

open Finset Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Atlas (Cell)
open Spherical.Pressure.Geometry (contact close)
open QFTInfra.Foundation (Point)
open Lens (View)
open Observe (Admitted)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {U r : ℝ}
    {c : Point 2} {v : View F c r} {J g : Graph} {side : Bool}
    {m n b : ℕ} {A s : ℝ} {ha : 0 ≤ A}

theorem full {S : Finset (Cell m)} (h : M.Valid Cell.center s S g) (hs : M.radius*s ≤ 1) :
    Folded.Full M g :=
  ⟨⟨h.2.1,h.2.2.1,fun i => (Mixed.Pocket.radius_bound h i).trans hs⟩,h.1,h.2.2.2.1⟩

theorem fits {P S : Finset (Cell m)} (hu : 0 < U) (hd : 16*(U*F.period) ≤ M.guard)
    (hc : Covers (obstacle v M U side J) P) (hm : 0 < m)
    (hA : 3*M.radius ≤ A) (hR : 4 ≤ M.radius) (hS : (contact m A ha).Apart P S)
    (hs : M.radius*(1/(m:ℝ)) ≤ 1) (hg : M.Valid Cell.center (1/(m:ℝ)) S g) :
    Admitted v M U side J g :=
  admitted hu hd (full hg hs) ((hc.fine hm hA hR hS).clear hg)

variable {P S : Finset (Cell (n*b))}

theorem active (hu : 0 < U) (hd : 16*(U*F.period) ≤ M.guard)
    (hc : Covers (obstacle v M U side J) P) (hn : 0 < n) (hb : 4 ≤ b)
    (hA : 3*M.radius ≤ A) (hR : 4 ≤ M.radius) (hS : (Spherical.Pressure.Geometry.close n b A ha).Apart P S)
    (hs : Measure.span M n ≤ 1) : Measure.Room v M U side J n S := by
  have ht := hc.coarse hn hb hA hR hS
  refine ⟨fun i hi => (ht i hi _ (pole_mem v M hu side J)).le,?_⟩
  intro t hsub f hf
  have he : Distant M (obstacle v M U side J) ((1/(n:ℝ))/2) t := fun j hj => ht j (hsub hj)
  exact admitted hu hd (full hf hs) (he.clear hf)

theorem holds (hn : 0 < n) (hb : 4 ≤ b)
    (hA : 3*M.radius ≤ A) (hS : (Spherical.Pressure.Geometry.close n b A ha).Apart P S)
    (hg : Admitted v M U side J g) (hp : M.Valid Cell.center (1/((n*b:ℕ):ℝ)) P g) :
    Measure.Hold v M U side J n S g := by
  refine ⟨hg,?_⟩
  intro i hi j
  obtain ⟨x,hx,hx'⟩ := hp.2.2.2.2 j
  have he : A/(3*n) < dist x.center i.center := lt_of_not_ge (hS x hx i hi)
  have hv : 4 ≤ (b:ℝ) := by exact_mod_cast hb
  have ht := (by norm_num : (0:ℝ)<4).trans_le hv
  have hq : Measure.span M n + M.radius*(1/((n*b:ℕ):ℝ)) ≤ A/(3*n) := by
    rw [Measure.span,Nat.cast_mul]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hA ht.le,
      mul_le_mul_of_nonneg_left hv M.radius_pos.le,M.radius_pos]
  have hi' := dist_triangle x.center (g.point j) i.center
  rw [dist_comm x.center (g.point j),dist_comm (g.point j) i.center] at hi'
  linarith only [hi',hx',he,hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone
end
