module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Column

/-! Sum the native shell integral for the full real velocity vector before extracting its Taylor coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (column matrix sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
local notation "R" => raw F o η x
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {W : Values} (S : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (hp : G.protect = F.protect)
    {K u r b : ℝ} {X : Finset Site}
    (h : Ample G T K) (hs : Start.Contact.Setup G T u)
local notation "V" => column e S v
local notation "D" => matrix e S
local notation "L" => sampled (shrink S) η x
open Joint.Density (staged funded)
open Transfer.Shell (Root)
variable [Nonempty κ] (ha : Ample F T F.bound) (hf : Fit F) (ht : Slot.Placement F (1/3))
local notation "H" => F.halo T S.density rfl S.motor.zeroth S.motor.zeroth_weight
local notation "Y" => F.diagram.pull (F.husk T) (F.measurable_husk T)
local notation "M" => staged S.density rfl (F.husk T) (F.measurable_husk T)
  (F.shells T) (F.measurableSet_shells T) Y T.fine
local notation "P" => (fun p n => F.husk T (p,n))
local notation "g₀" => F.grain (r := d) T.fine (F.husk T) (F.shells T)

include e ha hf ht in
theorem halo_series :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ p : Rooted, Room.ClearAt F p.1 p.2.1 →
      HasSum (fun n => F.ratio.val^n * S.motor.zeroth.form (R τ) n *
        ∫ y, ∑ i : Fin d, v τ i * (g₀ (((p,n),i),y) *
          S.density.form (R τ) (P p n,F.around T.fine (P p n) y,i)))
        (∑ i, v τ i * (H).form (R τ) (p,i)) := by
  filter_upwards [tally e (M) (F.rest d) S.motor.zeroth S.motor.zeroth_weight,
    region (T := T) e S.density rfl (F.husk T) (F.measurable_husk T)
      (F.shells T) (F.measurableSet_shells T) (Y)] with τ h₁ h₂ p hp₀
  have h₃ := funded S.density rfl (F.husk T) (F.measurable_husk T)
    (F.shells T) (F.measurableSet_shells T) (Y) (F.rest d) p T.fine
    (fun _ n => ha.husk_price p.1 p.2.1 p.2.2 n)
  refine (hasSum_sum (s := univ) (fun i _ => (h₁ (p,i) (h₃ i)).mul_left (v τ i))).congr_fun
    fun n => ?_
  have hn : (P p n).1 ≠ 0 := by
    change p.1.1 + (_ + 1) ≠ 0
    omega
  have hr := h₂ (p,n) hn (P p n) rfl rfl (ha.halo hf ht hp₀ p.2.2 n)
  rw [integral_finsetSum _ (fun i _ => ((hr i).1).const_mul (v τ i)),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,← (hr i).2]
  exact mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
