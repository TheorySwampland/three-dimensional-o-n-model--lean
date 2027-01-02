module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Price

/-! Restore the multiplier carried by each magnetic mark and charge the exact original point inputs. The bound applies to every finite set of paid slots, including the empty set. -/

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

open Seed.Cap.Occupied.History (native_pos)

theorem Attached.charged (ha : Attached b S h t V p L)
    (hL : 0 ≤ L) (hD : (1+L)*D ≤ 1) (hD' : D ≤ 1)
    (hp : Parts z g h S) (hg : Growth a b M) (hθ : θ.val ≤ A.loss)
    (c : ℝ) (q : ι → ℝ)
    (hq : ∀ i ∈ S, |c| ^ Flow.count (h i).word.2 * native A (t i) (h i) ≤ q i) :
    |c| ^ Flow.count g.word.2 * Background.price A a.point a.height D θ g ≤
      exp (θ.val * residual F M L (∑ i ∈ S, ((V i).card:ℝ))) * ∏ i ∈ S, q i := by
  refine (mul_le_mul_of_nonneg_left (ha.price hL hD hD' hp hg hθ)
    (pow_nonneg (abs_nonneg c) _)).trans ?_
  rw [hp.marks,mul_left_comm,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun i _ => mul_nonneg (pow_nonneg (abs_nonneg c) _) (native_pos ..).le) hq)
    (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint
end
