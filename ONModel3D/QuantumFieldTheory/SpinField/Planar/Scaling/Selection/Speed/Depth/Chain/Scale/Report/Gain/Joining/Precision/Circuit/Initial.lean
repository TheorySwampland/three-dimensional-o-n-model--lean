module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Series

/-! Recover the full-plane seed as the norm limit of the stopped labelled activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Filter Network Network.Flow
open Acceleration.Start (Recipe)
open Precision.Seed (Inputs Registered Cost coeff)
open scoped Topology Classical


open Acceleration.Support (Space)
open Acceleration.Start (Source)
open Precision.Seed (Bare activity initial_registered augment augmented joint_size)
variable {κ A V ι : Type} [Fintype A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {u r B K C t a L : ℝ} {X : Finset Site} {η θ : Wide}
    {S : Source F u r θ V} {J : Site → A → V →L[ℝ] Space F (r/2) r {0}}
    {U W : Site → A → Space F (r/2) r {0}}
    {v : V} {v' : ι → V} {f : Filter ι}

theorem initial_limit (D : Bare F u r X η θ B) (hx : X.Nonempty)
    (hb : Precision.Seed.allowance θ (K+C) ≤ B) (h : Precision.Seed.Rows S J U W K C t)
    (hs : Precision.Seed.Small A (Acceleration.Start.factor B (θ.val-η.val)) (max 1 L) a t)
    (hv : Tendsto v' f (𝓝 v)) (hu : ∀ᶠ j in f, ‖v' j‖ ≤ L*‖t‖) :
    Tendsto (fun j => activity D S J U W t (v' j)) f (𝓝 (activity D S J U W t v)) := by
  have hw : Tendsto (fun j => (t,t,v' j)) f (𝓝 (t,t,v)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hv)
  refine tendsto_pi_nhds.mpr fun c => series_limit
    (initial_registered (augment S) (augmented J U W t) W D c)
    (h.bound.cost hx D hb c) hw ?_
  have hf := Precision.Seed.factor_nonneg (Acceleration.Start.factor_one D.one (sub_pos.mpr D.room))
  exact hu.mono fun _ hj => (mul_le_mul_of_nonneg_left (joint_size (joint_size hj)) hf).trans hs.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
