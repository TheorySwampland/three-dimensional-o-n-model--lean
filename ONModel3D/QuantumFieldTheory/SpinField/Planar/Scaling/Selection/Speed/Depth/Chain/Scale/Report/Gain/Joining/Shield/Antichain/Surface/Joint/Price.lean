module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Extent
import Mathlib.Tactic.Ring

/-! Charge the whole retained graph by the product of the actual native prices without an extra vacuum factor per slot. The original powers of the leg and mark costs are equal on both sides. -/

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

open Seed.Cap.Occupied.History (size_nonneg)

theorem Attached.price (ha : Attached b S h t V p L)
    (hL : 0 ≤ L) (hD : (1+L)*D ≤ 1) (hD' : D ≤ 1)
    (hp : Parts z g h S) (hg : Growth a b M) (hθ : θ.val ≤ A.loss) :
    Background.price A a.point a.height D θ g ≤
      exp (θ.val * residual F M L (∑ i ∈ S, ((V i).card:ℝ))) *
        ∏ i ∈ S, native A (t i) (h i) := by
  have hh := mul_le_mul_of_nonneg_left (ha.extent_bound hL hD hD' hp hg F) θ.nonneg
  rw [mul_add] at hh
  have hu := hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right hθ
    (sum_nonneg fun i _ => size_nonneg F (t i) (h i))) _)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu)
    (mul_nonneg (pow_nonneg A.cost_pos.le g.word.1)
      (pow_nonneg A.mark_pos.le (Flow.count g.word.2)))) ?_
  unfold native
  rw [hp.marks,hp.length,prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,← Real.exp_sum,← mul_sum,Real.exp_add]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Joint
end
