module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Configure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Gap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A single long-step contraction works for all supports in any fixed finite domain. The mesh may be chosen after that contraction. -/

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

theorem Budget.of_mark (hm : M.mark = Spherical.Mixed.Magnetic.mark l η)
    (hc : M.cost ≤ G.cost) (hr : F.ratio.val = G.ratio.val)
    (hn : 1/(n:ℝ) ≤ 1/8) (hs : 16*(1/(n:ℝ)) ≤ ρ.val)
    (ha : 32^3*a.val ≤ θ.val) (hη : η.val + a.val ≤ θ.val) :
    Budget M G n ρ a θ l.a := by
  have hp := zero_lt_one.trans_le l.one
  refine ⟨hn,hs,ha,hc.trans ?_,?_⟩
  · exact le_mul_of_one_le_right G.cost_pos.le (Real.one_le_exp_iff.mpr
      (by linarith only [hη,η.nonneg]))
  rw [hm,Spherical.Mixed.Magnetic.mark,hr,abs_of_pos hp,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hη]))
    (markPrice_pos G.ratio.property).le

theorem mesh (hr : ρ.val ≤ 1) (hu : u ≤ 1) (hm : 20 ≤ M.radius) :
    ∃ n : ℕ, 0 < n ∧ 1/(n:ℝ) ≤ 1/8 ∧ 16*(1/(n:ℝ)) ≤ ρ.val ∧
      2/(n:ℝ) + ρ.val*u ≤ M.radius*(1/(n:ℝ)) := by
  let n := ⌈16/ρ.val⌉₊
  have hp : 0 < ρ.val := ρ.property
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hz : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hl : 16 ≤ (n:ℝ)*ρ.val := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hb : (16:ℝ) ≤ n := hl.trans (mul_le_of_le_one_right hz.le hr)
  have ht : (n:ℝ)*ρ.val ≤ 17 := by
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 16/ρ.val)) hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
    exact hh.le.trans (by linarith only [hr])
  refine ⟨n,hn,?_,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hb])
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ hz,mul_comm ρ.val]
    exact hl
  have h := mul_le_of_le_one_right (mul_pos hz hp).le hu
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hz,add_mul,div_mul_cancel₀ _ hz.ne']
  linarith only [h,ht,hm]

theorem center (F : Frame κ) (X : Finset Site) (u r : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ X, (Slot.scale F j).val*(u+|r| * ‖x‖) ≤ 1 := by
  refine (eventually_all_finset X).mpr fun x _ => ?_
  have hr : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr F.ratio.property).le
    (inv_lt_one_of_one_lt₀ hr)
  have he := (ht.mul_const (u+|r| * ‖x‖))
  rw [zero_mul] at he
  filter_upwards [he.eventually_le_const (by norm_num : (0:ℝ)<1)] with j hj
  rwa [Slot.scale_val,← inv_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
