module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Piece
import Mathlib.Analysis.Normed.Group.Tannery

/-! Read the energy coefficient by a true limit of remote letter
experiments. A single cubic layer weight dominates every depth.
The resulting functional is defined on the full regular core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation

open Critical MeasureTheory Reference Meet.Reading Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open LocalTest (regular)
open Orbit.Moment (price size total)
open scoped RealInnerProductSpace Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ} (a : Observation v d w)

theorem local_limit {n : ℕ} (f : (↥(box n) → A) → ℝ) :
    Tendsto (fun k => a.gauge d k ((Hilbert.tests v.q).expand (box n) f)) atTop
      (𝓝 ((Model.ball n).val^d * ⟪(v.cylinder f).read v.system,w⟫)) := by
  obtain ⟨α,hg⟩ := Annulus.gap v.system
  have hp := sub_pos.mpr (a.low.trans_lt hg.1)
  have hv := (a.depth n).rpow_const (p := α-d) (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hv
  have ht := ((hv.const_mul ((Model.ball n).val^d)).mul_const
    ‖(v.cylinder f).read v.system‖).mul_const ‖a.state-w‖
  rw [mul_zero,zero_mul,zero_mul] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans v.wide)).eventually
    (eventually_gt_atTop (4*((n:ℝ)+1)))] with k hk
  rw [Real.norm_eq_abs,Exterior.gauge_apply,a.match_field n f k hk]
  exact estimate hg a.mode a.state_sub (a.unit hk) (a.scale_pos k) (a.mul_radius n k)

theorem piece_bound (x : regular v.fixed) (k n : ℕ) :
    ‖a.gauge d k (piece x n).val‖ ≤ a.cost * price v.fixed 3 2 x.val n := by
  obtain ⟨f,hf⟩ := v.representative (piece x n) (piece_local x n)
  have hb := a.bound f k
  rw [← hf] at hb
  simpa only [Real.norm_eq_abs,price,Orbit.weight,Nat.cast_ofNat,← toReal_eLpNorm,
    ← Lp.norm_def] using! hb

theorem limit (x : regular v.fixed) :
    ∃ z : ℝ, Tendsto (fun k => a.gauge d k x.val) atTop (𝓝 z) ∧
      ‖z‖ ≤ a.cost * size v.fixed 3 2 x.val := by
  choose F hF using fun n => v.representative (piece x n) (piece_local x n)
  let g := fun n => (Model.ball n).val^d * ⟪(v.cylinder (F n)).read v.system,w⟫
  let h (k n : ℕ) := a.gauge d k (piece x n).val
  let u (n : ℕ) := a.cost * price v.fixed 3 2 x.val n
  have hg (n) : Tendsto (fun k => h k n) atTop (𝓝 (g n)) := by
    unfold h
    simp_rw [hF n]
    exact a.local_limit _
  have hu : HasSum u (a.cost * size v.fixed 3 2 x.val) :=
    (total v.fixed 3 2 le_rfl x).mul_left _
  have ht : Tendsto (fun k => ∑' n, h k n) atTop (𝓝 (∑' n, g n)) :=
    tendsto_tsum_of_dominated_convergence hu.summable hg
      (Eventually.of_forall (a.piece_bound x))
  have hb (n) : ‖g n‖ ≤ u n := le_of_tendsto' (hg n).norm fun k => a.piece_bound x k n
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg (g n)) hb hu.summable
  refine ⟨∑' n, g n,ht.congr (fun k => ?_),
    (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb hu.summable).trans_eq hu.tsum_eq)⟩
  exact ((a.gauge d k).hasSum (Meet.Restart.Layer.slice_hasSum v.fixed x)).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation
end
