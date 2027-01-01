module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Choice

/-! Choose a common scale and mesh after the actual model and the local slot cost have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Acceleration.Support (Fiber Carrier)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {M : Model F}
    {z : Spherical.Atlas.Space} {hz : ‖z‖ = 1}
    {A B D u r : ℝ} {n : ℕ} {X V W : Finset Site} {ρ : Spacing}

open Activation.Record.Arc
open Real (exp)

variable {I Z : Type} {a θ : Wide} {c : ℝ}

open Filter
open scoped Topology
variable {o : F.Tables} {l : Grade.Gain F o} {η : Wide}

theorem Room.choose (h₁ : G.period = F.period) (h₂ : G.long = F.long)
    (hp : 2*M.guard ≤ G.protect) (hm : 20 ≤ M.radius)
    (hmark : M.mark = Spherical.Mixed.Magnetic.mark l η)
    (hc : M.cost ≤ G.cost) (ha : 32^3*a.val ≤ θ.val) (hη : η.val+a.val ≤ θ.val)
    (X : Finset Site) (r : ℝ) (hu : u ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∃ n, Room M G u r X n (Slot.scale F j) ∧
      Budget M G n (Slot.scale F j) a θ l.a := by
  filter_upwards [center F X u r] with j hj
  have hs := Slot.scale_le_one F j
  obtain ⟨n,hn,hw,hg,hb⟩ := mesh hs hu hm
  have hr : (Slot.scale F j).val*u ≤ 1 :=
    (mul_le_of_le_one_right (Slot.scale F j).property.le hu).trans hs
  have h : Room M G u r X n (Slot.scale F j) :=
    ⟨h₁,h₂,hp,hn,⟨_,Slot.scale_lattice F j⟩,hr,hb,hj⟩
  exact ⟨n,h,Budget.of_mark hmark hc h.ratio.symm hw hg ha hη⟩

theorem Room.pair (h₁ : G.period = F.period) (h₂ : G.long = F.long)
    (hp : 2*M.guard ≤ G.protect) (hm : 20 ≤ M.radius)
    (hmark : M.mark = Spherical.Mixed.Magnetic.mark l η)
    (hc : M.cost ≤ G.cost) (ha : 32^3*a.val ≤ θ.val) (hη : η.val+a.val ≤ θ.val)
    (V W : Finset Site) (r : ℝ) (hu : u ≤ 1) :
    ∃ j n, Room M G u r V n (Slot.scale F j) ∧ Room M G u r W n (Slot.scale F j) ∧
      Budget M G n (Slot.scale F j) a θ l.a := by
  obtain ⟨j,n,h,b⟩ := (Room.choose h₁ h₂ hp hm hmark hc ha hη (V ∪ W) r hu).exists
  exact ⟨j,n,h.restrict subset_union_left,h.restrict subset_union_right,b⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
