module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Shift
import Mathlib.Tactic.Linarith

/-! Evaluate an exterior low-mode functional on the conditional
expectation of an arbitrary bounded local field observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Critical MeasureTheory Reference Stress Finset
open Selection.Letter.Packet Selection.Letter.Packet.Field
open Selection.Meet Selection.Meet.Reading
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent width_extent)
open Equator.Rigid (normalizedLaw normalizedKernel)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {μ Q : FieldLaw 2} {m : ℕ} {Δ a : ℝ} {q : Letters A}
    {J : Channel (width m) A} {W : Reader A} {H : Field 2 → ℝ} {F : Hilbert q}

open Filter Low
open Stress.Insertion.Radial (flow flow_symm)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Annulus (Local)
open scoped Topology

variable {v : Model Q Δ m A} {w : space Q Δ} {d : ℝ} {n k : ℕ} {Y : Hilbert v.q}

private theorem integral (e : Exterior v w) (hr : Reports (normalizedLaw Q) v.W Y H)
    (h : Local (Model.ball n) H) (hk : 4*((n:ℝ)+1) < (width m:ℝ)^(k+1)) :
    ⟪e.letter,(Orbit.step v.fixed ^ (k+1)) Y⟫ =
      ⟪h.read v.system,
        flow (magneticExtension (normalizedKernel Q)) Δ (e.radius n (k+1)) e.state⟫ := by
  have ht := e.unit hk
  let u : Spacing := ⟨e.radius n (k+1),ht.1⟩
  let r := extent m k
  have hs := Annulus.shrink_eq (Model.ball n) r
  let z := h.scale Δ r hs
  have he := Radial.crossed v.system 0 (t := u) (e.magnify n k) ht.2 (z.vector v.system) e.field
  rw [← flow_symm v.system.geometry.conformal v.system.geometry.bounded ht]
  rw [← h.read_scale v.system r hs]
  refine (hr.tree ((h.mem _ 1).integrable le_rfl) e.T e.f k).trans (Eq.trans ?_ he)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [z.represents v.system,e.moment.coeFn_toLp] with ω hx hy
  change _ = ⟪(z.vector v.system).val ω,e.moment.toLp _ ω⟫
  simp only [Real.inner_apply,hx,hy,Function.comp_apply,r]

private theorem ball_read (o : Observation v d w) {x : LocalTest.regular v.fixed}
    (hr : Reports (normalizedLaw Q) v.W x.val H) (h : Local (Model.ball n) H) :
    o.read x = (Model.ball n).val^d * ⟪h.read v.system,w⟫ := by
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (o.tendsto x)) ?_
  obtain ⟨α,hg⟩ := Annulus.gap v.system
  have hp := sub_pos.mpr (o.low.trans_lt hg.1)
  have hv := (o.depth n).rpow_const (p := α-d) (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hv
  have ht := ((hv.const_mul ((Model.ball n).val^d)).mul_const
    ‖h.read v.system‖).mul_const ‖o.state-w‖
  rw [mul_zero,zero_mul,zero_mul] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_add_atTop_iff_nat 1).mpr ht)
  have hw := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans v.wide)
  filter_upwards [((tendsto_add_atTop_iff_nat 1).mpr hw).eventually
    (eventually_gt_atTop (4*((n:ℝ)+1)))] with k hk
  rw [Real.norm_eq_abs,Exterior.gauge_apply,integral o.toExterior hr h hk]
  exact Low.estimate hg o.mode o.state_sub (o.unit hk) (o.scale_pos (k+1)) (o.mul_radius n (k+1))

theorem Reports.read {r : Spacing} (o : Observation v d w) {x : LocalTest.regular v.fixed}
    (hr : Reports (normalizedLaw Q) v.W x.val H) (h : Local r H) :
    o.read x = r.val^d * ⟪h.read v.system,w⟫ := by
  obtain ⟨n,hn⟩ := exists_nat_ge r.val
  have hle : r.val ≤ (Model.ball n).val := by
    change r.val ≤ 2*((n:ℝ)+1)
    linarith only [hn,r.property]
  exact (ball_read o hr (h.enlarge hle)).trans (o.enlarge h hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
