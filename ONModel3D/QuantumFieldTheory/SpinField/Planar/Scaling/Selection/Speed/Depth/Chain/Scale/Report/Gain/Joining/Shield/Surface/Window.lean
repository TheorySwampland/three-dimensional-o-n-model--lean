module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines

/-! One common contraction of all the marked and ordinary supports into a bounded stereographic chart. -/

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

open Stress.Fixed.Construction.Mesh.Root (embed)

structure Room (M : Model F) (G : Frame κ) (u r : ℝ)
    (X : Finset Site) (n : ℕ) (ρ : Spacing) : Prop where
  period : G.period = F.period
  long : G.long = F.long
  guard : 2*M.guard ≤ G.protect
  positive : 0 < n
  scale : ∃ j : ℤ, ρ.val = F.period^j
  reach : ρ.val*u ≤ 1
  width : 2/(n:ℝ) + ρ.val*u ≤ M.radius*(1/(n:ℝ))
  central : ∀ x ∈ X, ρ.val*(u+|r| * ‖x‖) ≤ 1

namespace Room

variable (h : Room M G u r X n ρ) (w : Fiber G u r X)

include h

theorem restrict (hv : V ⊆ X) : Room M G u r V n ρ :=
  { h with central := fun _ hx => h.central _ (hv hx) }

theorem ratio : G.ratio.val = F.ratio.val := by
  change G.period^G.long = F.period^F.long
  rw [h.period,h.long]

theorem guard_pos : 0 < G.protect := by
  linarith only [h.guard,M.guard_pos]

theorem bound (i : Fin w.val.1) :
    QFTInfra.Foundation.radius ((Slot.shrinkBy ρ w.val).2 i).center ≤ 2 := by
  obtain ⟨x,hx,hh⟩ := w.property.2.2 i
  have hp := mul_pos h.guard_pos ((w.val.2 i).last_pos G.ratio_ge)
  have hb : ‖(w.val.2 i).center‖ ≤ u+|r| * ‖x‖ := by
    have he := dist_triangle (w.val.2 i).center (r • embed x) 0
    rw [dist_zero_right,dist_zero_right,dist_eq_norm,norm_smul,Real.norm_eq_abs,
      Stress.Fixed.Construction.Mesh.Height.embed_norm] at he
    linarith only [he,hh,hp]
  refine (Current.Multiple.radius_le_norm _).trans ?_
  change 2 * ‖(Item.scale ρ (w.val.2 i)).center‖ ≤ 2
  rw [Item.center_scale,norm_smul_of_nonneg ρ.property.le]
  exact mul_le_of_le_one_right (by norm_num)
    ((mul_le_mul_of_nonneg_left hb ρ.property.le).trans (h.central _ hx))

theorem tuned : F.Tuned (Slot.shrinkBy ρ w.val) := by
  obtain ⟨j,hj⟩ := h.scale
  refine Slot.tuned_shrink F hj ?_
  intro i
  exact Slot.tuned_of_power F (p := G.octave (w.val.2 i).first)
    (by rw [← h.period]; exact (w.property.2.1 i).symm)

theorem legal : Legal G.protect F.ratio.val (Slot.shrinkBy ρ w.val).2 := by
  rw [← h.ratio]
  exact (legal_scale _ _).mpr w.property.1

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
