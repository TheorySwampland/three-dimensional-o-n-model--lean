module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Clip

/-! Restrict the vector to one finite support, where pointwise convergence gives norm convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Filter Finset Network Network.Flow Acceleration
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Seed (Bare activity along)
open Turn.Draw.Local (keep keep_apply keep_norm)
open scoped Classical Topology

variable {κ A V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Frame κ}
    {u r B K C t a L : ℝ} {η θ : Wide} {X : Finset Site}
    {S : Start.Source F u r θ (Sheet Site V)} {J : A → V →L[ℝ] Space F (r/2) r {0}}
    {U W : Site → A → Space F (r/2) r {0}}
    {f : Filter ι} {v : Sheet Site V} {v' : ι → Sheet Site V}

theorem keep_limit (hv : ∀ x ∈ X, Tendsto (fun j => v' j x) f (𝓝 (v x))) :
    Tendsto (fun j => keep (fun _ => V) (· ∈ X) (v' j)) f
      (𝓝 (keep (fun _ => V) (· ∈ X) v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : ∀ᶠ j in f, ∀ x ∈ X, dist (v' j x) (v x) < ε/2 :=
    (eventually_all_finset X).mpr fun x hx => Metric.tendsto_nhds.mp (hv x hx) _ (half_pos hε)
  filter_upwards [he] with j hj
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le ?_) (half_lt_self hε)
  intro x
  change ‖keep (fun _ => V) (· ∈ X) (v' j) x - keep (fun _ => V) (· ∈ X) v x‖ ≤ _
  rw [keep_apply,keep_apply]
  split
  · rename_i hx
    rw [← dist_eq_norm]
    exact (hj _ hx).le
  rw [sub_zero,norm_zero]
  exact (half_pos hε).le

theorem sheet_limit [Fintype A] (D : Bare F u r X η θ B) (hx : X.Nonempty)
    (hb : Precision.Seed.allowance θ (K+C) ≤ B)
    (h : Precision.Seed.Rows S (along J) U W K C t)
    (hs : Precision.Seed.Small A (Start.factor B (θ.val-η.val)) (max 1 L) a t)
    (hv : ∀ x ∈ X, Tendsto (fun j => v' j x) f (𝓝 (v x))) (hu : ∀ᶠ j in f, ‖v' j‖ ≤ L*‖t‖) :
    Tendsto (fun j => activity D S (along J) U W t (v' j)) f
      (𝓝 (activity D S (along J) U W t v)) := by
  let P := keep (fun _ => V) (· ∈ X)
  have eq (w : Sheet Site V) :
      activity D S (along J) U W t (P w) = activity D S (along J) U W t w := by
    refine activity_on S (along J) U D W t ?_
    intro x hx a
    rw [Precision.Seed.along_apply,Precision.Seed.along_apply]
    exact congrArg (J a) ((keep_apply _ _ _).trans (ite_eq_left hx))
  have hm : ∀ᶠ j in f, ‖P (v' j)‖ ≤ L*‖t‖ := hu.mono fun j hj =>
    (P.le_of_opNorm_le (keep_norm _) _).trans (by rw [one_mul]; exact hj)
  have he : Tendsto (fun j => P (v' j)) f (𝓝 (P v)) := keep_limit hv
  simpa only [eq] using initial_limit D hx hb h hs he hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
