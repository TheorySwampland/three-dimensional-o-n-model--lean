module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Price
import Mathlib.Tactic.Ring

/-! Register a whole finite Euclidean word on the sphere, using the same pole for every leg. -/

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
variable {I Z : Type}

def image (z : Atlas.Space) (hz : ‖z‖ = 1) (ρ : Spacing) (w : Flow.Family) :=
  Graph.single z hz (Slot.shrinkBy ρ w)

theorem measurable_image (z : Atlas.Space) (hz : ‖z‖ = 1) (ρ : Spacing) :
    Measurable (image z hz ρ) :=
  (Graph.measurable_single z hz).comp (Slot.measurable_shrinkBy ρ)

namespace Room

variable (h : Room M G u r X n ρ) (w : Fiber G u r X)
    (z : Atlas.Space) (hz : ‖z‖ = 1)

include h

theorem last_le (i : Fin w.val.1) :
    M.guard * (image z hz ρ w.val).finalScale F.ratio.val i ≤ ρ.val*u := by
  obtain ⟨x,_,hh⟩ := w.property.2.2 i
  have hl : M.guard ≤ G.protect := by linarith only [M.guard_pos,h.guard]
  have hp := ((w.val.2 i).last_pos G.ratio_ge).le
  change M.guard * (Atlas.unit _ * (Item.scale ρ (w.val.2 i)).last F.ratio.val) ≤ _
  rw [Item.last_scale,← h.ratio]
  refine (mul_le_mul hl (mul_le_of_le_one_left (mul_nonneg ρ.property.le hp)
    (Atlas.unit_le _)) (mul_nonneg (Atlas.unit_pos _).le (mul_nonneg ρ.property.le hp))
    h.guard_pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg _)).trans hh.le)
    ρ.property.le

theorem valid :
    M.Valid Atlas.Cell.center (1/(n:ℝ)) (univ : Finset (Atlas.Cell n)) (image z hz ρ w.val) := by
  refine ⟨h.tuned w,protected_chart (zero_lt_one.trans_le M.guard_pos)
    h.guard F.ratio_ge (h.bound w) (h.legal w),
    Graph.internal_of_bounded (h.bound w) (fun i => (h.last_le w z hz i).trans h.reach),
    fun i _ => h.bound w i,?_⟩
  intro i
  have he : ‖(image z hz ρ w.val).point i‖ = 1 := Atlas.chart_norm ..
  obtain ⟨x,hx⟩ := Atlas.cover h.positive he
  refine ⟨x,mem_univ _,(add_le_add hx (h.last_le w z hz i)).trans ?_⟩
  rw [show 4 * Atlas.gap n = 2/(n:ℝ) by rw [Atlas.gap]; ring]
  exact h.width

def place (h : Room M G u r X n ρ) (z : Atlas.Space) (hz : ‖z‖ = 1)
    (w : Label.State I Z G u r X) : Surface.State I Z M n :=
  (w.1,⟨image z hz ρ w.2.val,h.valid w.2 z hz⟩)

theorem measurable_place :
    Measurable (place (I := I) (Z := Z) h z hz) :=
  measurable_fst.prodMk
    (((measurable_image z hz ρ).comp (measurable_subtypeVal.comp measurable_snd)).subtype_mk)

theorem nest_place (hv : V ⊆ X) (w : State I Z G u r V) :
    h.place z hz (forget (nest hv w)) = (h.restrict hv).place z hz (forget w) := rfl

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
