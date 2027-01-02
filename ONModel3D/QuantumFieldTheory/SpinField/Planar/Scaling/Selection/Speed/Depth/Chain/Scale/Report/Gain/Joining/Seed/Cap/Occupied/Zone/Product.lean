module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone.Room
import Mathlib.Tactic.Linarith

/-! Localize products of normal measures directly on the union of their native graphs. The separation test and the support assigned to the union may use different spatial scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone

open Finset Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model position pool_point pool_final)
open Spherical.Projection.Registration.Patch (Separated union)
open Spherical.Pressure.Convolution
open Spherical.Atlas (Cell)
open QFTInfra.Foundation (Point)
open Lens (View)
open Observe (Admitted)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {U r s t : ℝ}
    {c : Point 2} {v : View F c r} {J g h : Graph} {side : Bool}
    {m n : ℕ} {P S T : Finset (Cell m)} {x y : Space M s}

theorem localized_mul {X Y Z : Graph → Prop}
    (hx : Localized M s X x) (hy : Localized M s Y y)
    (he : ∀ g, X g → ∀ h, Y h → Z (union g h)) :
    Localized M s Z (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  refine ⟨combine M s a b,?_,project_product ..⟩
  refine ha.push M s (combine_left M s b) ?_
  intro g hg
  refine hb.push M s (combine_right M s _) ?_
  intro h hh
  rw [combine_raw]
  exact Carried.raw M s (he g hg h hh)

theorem separated (hg : M.Valid Cell.center t P g) (hh : M.Valid Cell.center t S h)
    (he : ∀ i ∈ P, ∀ j ∈ S, 2*(M.radius*t) < dist i.center j.center) :
    Separated M g h := by
  intro i j
  obtain ⟨a,ha,hi⟩ := hg.2.2.2.2 i
  obtain ⟨b,hb,hj⟩ := hh.2.2.2.2 j
  rw [dist_comm] at hi
  linarith only [hi,hj,he a ha b hb,dist_triangle a.center (g.point i) b.center,
    dist_triangle (g.point i) (h.point j) b.center]

def Located (v : View F c r) (M : Model F) (U : ℝ) (side : Bool) (J : Graph)
    {m : ℕ} (P : Finset (Cell m)) (g : Graph) : Prop :=
  Admitted v M U side J g ∧ M.Valid Cell.center (1/(m:ℝ)) P g

theorem Located.mono (hg : Located v M U side J P g) (he : P ⊆ T) :
    Located v M U side J T g := by
  refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2.1,?_⟩
  intro i
  obtain ⟨a,ha,hi⟩ := hg.2.2.2.2.2 i
  exact ⟨a,he ha,hi⟩

theorem Located.mul (hg : Located v M U side J P g) (hh : Located v M U side J S h)
    (ha : Separated M g h) : Located v M U side J (P ∪ S) (union g h) := by
  have hv := hg.1.multiply hh.1 ha
  refine ⟨hv,hv.1.full.tuned,hv.1.full.safety,hv.1.full.internal,hv.1.full.small_center,?_⟩
  intro i
  obtain ⟨⟨b,i⟩,rfl⟩ := (position (Projection.Registration.Patch.pair g h)).surjective i
  simp only [union,pool_point,pool_final]
  cases b
  · exact (hg.mono (show P ⊆ P ∪ S from subset_union_left)).2.2.2.2.2 i
  exact (hh.mono (show S ⊆ P ∪ S from subset_union_right)).2.2.2.2.2 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone
end
