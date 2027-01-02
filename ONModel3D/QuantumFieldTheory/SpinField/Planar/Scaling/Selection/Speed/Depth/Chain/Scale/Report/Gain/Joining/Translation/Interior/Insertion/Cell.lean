module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion.Local

/-! Push the exact activated row to the labelled local state. Its norm and vanishing degree are measured before any assignment or spherical test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion

open Finset Filter Network Network.Flow MeasureTheory
open Shield.Frontier.Letter.Activation.Record (Reading divided continuation)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (tensor)
open scoped Classical Topology

variable {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {T : Reading W} {θ : Wide} {m n : ℕ} {t : ℝ} {l : Filter ℝ}

set_option maxHeartbeats 800000

open Shield.Frontier.Letter.Activation (Label Record)
open Shield.Frontier.Letter.Activation.Route.Trace
  (State nest measurable_nest forget measurable_forget Kernels record tracked measurable_tracked)
open Shield.Frontier.Letter.Activation.Record
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η b χ : Wide} {B₀ : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r χ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η χ B₀ C K)
    {L δ : ℝ} {M X : Finset Site}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (ha : η.val < b.val) (hb : b.val < χ.val)

local notation "bare" => row Z₀ b₀ z P ha hb
local notation "entry₀" => unmarkedGraph Z₀ b₀ z P ha hb

def slot (t : ℝ) (M X : Finset Site) (j : ℕ) :=
  N.reindex (localize X) (localize_measurable X)
    (N.reindex forget measurable_forget (bare M t X j))

theorem slot_order (hm : M ⊆ Z₀.zone) {j : ℕ} (hj : j < X.card) :
    slot Z₀ b₀ z P ha hb t M X j = 0 := by
  rw [slot,row_order Z₀ b₀ z P ha hb hm t hj,map_zero,map_zero]

include d in
theorem row_near (hm : M ⊆ Z₀.zone) (ht : Z₀.Disk δ L) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ X ⊆ Z₀.zone, Summable (fun j => ‖t^j • bare M t X j‖) := by
  let H := ((record P).tighten ha hb).majorant
    (exp χ.val*seedCost (∑ i, ‖b₀.column i‖) L)^2
  have hh : ∀ᶠ t : ℝ in 𝓝 0, H*|t| ≤ 1/2 :=
    ((continuous_const.mul continuous_abs).tendsto 0).eventually_le_const (by norm_num)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) ht.pos,hh] with t hz hr
  exact row_summable Z₀ b₀ z P d ha hb hm ht (by simpa [Real.norm_eq_abs] using hz) hr

theorem slot_sum (h : Summable fun j => ‖t^j • bare M t X j‖) :
    ∑' j, t^j • slot Z₀ b₀ z P ha hb t M X j =
      N.reindex (localize X) (localize_measurable X) (entry₀ M t X) := by
  let B := (N.reindex (localize (I := I) (Z := Z) (F := F) (u := u) (r := r)
    (Y := Z₀.zone) X) (localize_measurable X)).comp (N.reindex forget measurable_forget)
  exact (show HasSum (fun j => t^j • slot Z₀ b₀ z P ha hb t M X j) _ by
    simpa only [map_smul] using! h.of_norm.hasSum.mapL B).tsum_eq

theorem slot_summable (h : Summable fun j => ‖t^j • bare M t X j‖) :
    Summable fun j => ‖t^j • slot Z₀ b₀ z P ha hb t M X j‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) h
  rw [slot,← map_smul,← map_smul]
  exact (N.reindex_bound ..).trans (N.reindex_bound ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion
end
