module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Discount
import Mathlib.Tactic.Linarith

/-! Pass from the aggregate gap to the exact spherical exponent. The constant one appears once, before multiplying the native prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Spherical.Mixed (Graph)
open Seed.Cap.Occupied.History (Cloud)
open scoped Classical
variable {ι : Type} {S : Finset ι} {g : Graph} {h : ι → Graph} {z : Space}
    {a b : Cloud} {D L : ℝ}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History.Cloud (actual shell)
variable {t : ι → ℝ} {V : ι → Finset Site} {p : ι → Site → Space}


open Seed.Cap.Occupied.History.Cloud (Growth)
open Acceleration.Start.Global.Background (extra)
variable {M : ℝ}

open Real (exp)
open Seed.Cap.Occupied.History (native)
open Spherical.Projection.Registration (Model)
open Acceleration.Start.Global
variable {κ : Type} {F : Frame κ} {θ : Wide} {A : Model F}

def residual (F : Frame κ) (M L n : ℝ) :=
  1 + gapRate F.ratio.val * (M + n*shell L)

theorem Attached.extent_bound (ha : Attached b S h t V p L)
    (hL : 0 ≤ L) (hD : (1+L)*D ≤ 1) (hD' : D ≤ 1)
    (hp : Parts z g h S) (hg : Growth a b M) (F : Frame κ) :
    Background.extent a.point a.height D g F ≤
      residual F M L (∑ i ∈ S, ((V i).card:ℝ)) +
        ∑ i ∈ S, Seed.Cap.Occupied.History.size F (t i) (h i) := by
  have hh := mul_le_mul_of_nonneg_left (ha.compensated hL hD hD' hp hg)
    (gapRate_pos F.ratio.val).le
  have hn : (g.word.1:ℝ) = ∑ i ∈ S, ((h i).word.1:ℝ) := by
    rw [hp.length,Nat.cast_sum]
  rw [Background.extent,hp.marks,hn,Nat.cast_sum]
  unfold residual Seed.Cap.Occupied.History.size
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint
end
