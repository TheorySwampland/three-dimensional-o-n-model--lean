module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Pairing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Tree
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Piece
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exterior table with the prescribed spectral projection reads the
physical coefficient by repeated posterior prediction. The annular gap
and a polynomial cylinder bound allow passage to the regular layer sum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Stress MeasureTheory Reference Meet.Reading Filter
open Letter.Packet Letter.Packet.Field
open Stress.Insertion.Radial (Eigen flow)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular reverse)
open Orbit.Moment (price total)
open scoped RealInnerProductSpace Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d α : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {w : space Q Δ} (hw : Eigen (magneticExtension (normalizedKernel Q)) Δ d w)
    (e : Low.Exterior v w)
    (hα : 0 ≤ α) (hd : d < α)
    (hr : e.state - w ∈ (Insertion.Radial.Band (magneticExtension (normalizedKernel Q)) Δ α)ᗮ)

private theorem match_gauge {n k : ℕ} (f : (↥(box n) → A) → ℝ)
    (hk : 4*((n:ℝ)+1) < (width m:ℝ)^k) :
    e.gauge d k ((Hilbert.tests v.q).expand (box n) f) =
      e.scale k ^ d * ⟪(v.cylinder f).read v.system,
        flow (magneticExtension (normalizedKernel Q)) Δ (e.radius n k) e.state⟫ := by
  rw [Low.Exterior.gauge_apply]
  congr 1
  cases k with
  | zero =>
    rw [pow_zero] at hk
    linarith only [hk,Nat.cast_nonneg (α := ℝ) n]
  | succ k => exact (Low.tree v e.remote e.f f k hk).trans (e.integral f hk)

include hw hα hr in
private theorem gauge_error {n k : ℕ} (f : (↥(box n) → A) → ℝ)
    (hk : 4*((n:ℝ)+1) < (width m:ℝ)^k) :
    |e.gauge d k ((Hilbert.tests v.q).expand (box n) f) -
        (Model.ball n).val^d * ⟪(v.cylinder f).read v.system,w⟫| ≤
      (Model.ball n).val^d * (e.radius n k)^(α-d) *
        ‖(v.cylinder f).read v.system‖ * ‖e.state-w‖ := by
  let X := (v.cylinder f).read v.system
  let U := flow (magneticExtension (normalizedKernel Q)) Δ (e.radius n k)
  have ht := e.unit hk
  have he : (Model.ball n).val^d * ⟪X,w⟫ = e.scale k ^ d * ⟪X,U w⟫ := by
    rw [e.mul_radius n k,Real.mul_rpow (e.scale_pos k).le ht.1.le,
      show U w = _ from hw _ ht,real_inner_smul_right,mul_assoc]
  have hs : (Model.ball n).val^d * (e.radius n k)^(α-d) =
      e.scale k ^ d * (e.radius n k)^α := by
    rw [e.mul_radius n k,Real.mul_rpow (e.scale_pos k).le ht.1.le,
      mul_assoc,← Real.rpow_add ht.1,add_sub_cancel]
  have hb := Multiple.Expansion.orthogonal_decay
    v.system.geometry.conformal v.system.geometry.bounded hα ht hr
  rw [match_gauge v e f hk]
  change |e.scale k ^ d * ⟪X,U e.state⟫ - (Model.ball n).val^d * ⟪X,w⟫| ≤ _
  rw [he,← mul_sub,← inner_sub_right,← map_sub,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (e.scale_pos k) d),hs]
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
    (Real.rpow_nonneg (e.scale_pos k).le _)).trans_eq ?_
  ring

include hw hα hd hr in
private theorem local_limit {n : ℕ} (f : (↥(box n) → A) → ℝ) :
    Tendsto (fun k => e.gauge d k ((Hilbert.tests v.q).expand (box n) f)) atTop
      (𝓝 ((Model.ball n).val^d * ⟪(v.cylinder f).read v.system,w⟫)) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans v.wide)
  have ht : Tendsto (fun k => e.radius n k) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (Model.ball n).val)).div_atTop (hp.const_mul_atTop e.R.property)
  have hu := ht.rpow_const (p := α-d) (Or.inr (sub_pos.mpr hd).le)
  rw [Real.zero_rpow (sub_pos.mpr hd).ne'] at hu
  have hb := ((hu.const_mul ((Model.ball n).val^d)).mul_const
    ‖(v.cylinder f).read v.system‖).mul_const ‖e.state-w‖
  rw [mul_zero,zero_mul,zero_mul] at hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [hp.eventually (eventually_gt_atTop (4*((n:ℝ)+1)))] with k hk
  rw [Real.norm_eq_abs]
  exact gauge_error v hw e hα hr f hk

private def cost (d : ℝ) : ℝ :=
  (4*e.R.val)^⌈d⌉₊ * ‖e.letter‖ + (2:ℝ)^⌈d⌉₊ * (‖w‖ + ‖e.state-w‖)

include hw hα hd hr in
private theorem gauge_bound {n : ℕ} (f : (↥(box n) → A) → ℝ) (k : ℕ) :
    ‖e.gauge d k ((Hilbert.tests v.q).expand (box n) f)‖ ≤
      cost v e d * (Orbit.weight ⌈d⌉₊ n * ‖(Hilbert.tests v.q).expand (box n) f‖) := by
  let F := (Hilbert.tests v.q).expand (box n) f
  have h₀ : 0 ≤ (4*e.R.val)^⌈d⌉₊ :=
    pow_nonneg (mul_nonneg (by norm_num) e.R.property.le) _
  have hR := e.R.property
  have hn : 0 ≤ Orbit.weight ⌈d⌉₊ n := zero_le_one.trans (Orbit.weight_one ..)
  rw [Real.norm_eq_abs]
  rcases le_or_gt ((width m:ℝ)^k) (4*((n:ℝ)+1)) with hk | hk
  · have hs : e.scale k ^ d ≤ (4*e.R.val)^⌈d⌉₊ * Orbit.weight ⌈d⌉₊ n := by
      refine (Real.rpow_le_rpow_of_exponent_le (e.scale_one k) (Nat.le_ceil d)).trans ?_
      rw [Real.rpow_natCast,Orbit.weight,← mul_pow]
      refine pow_le_pow_left₀ (e.scale_pos k).le ?_ _
      exact (mul_le_mul_of_nonneg_left hk hR.le).trans_eq (by ring)
    have hi := (abs_real_inner_le_norm e.letter (((Orbit.step v.fixed)^k) F)).trans
      (mul_le_mul_of_nonneg_left (Orbit.iterate_norm v.fixed k F) (norm_nonneg _))
    rw [Low.Exterior.gauge_apply,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (e.scale_pos k) d)]
    refine (mul_le_mul hs hi (abs_nonneg _)
      (mul_nonneg h₀ hn)).trans ?_
    unfold cost
    calc
      _ = ((4*e.R.val)^⌈d⌉₊ * ‖e.letter‖) * (Orbit.weight ⌈d⌉₊ n * ‖F‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (mul_nonneg hn (norm_nonneg _))
  have ht := e.unit hk
  have hfade := Real.rpow_le_one ht.1.le ht.2 (sub_nonneg.mpr hd.le)
  have h₁ : (Model.ball n).val^d ≤ (2:ℝ)^⌈d⌉₊ * Orbit.weight ⌈d⌉₊ n := by
    have hb : (1:ℝ) ≤ (Model.ball n).val := by
      change 1 ≤ 2*((n:ℝ)+1)
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    exact (Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil d)).trans_eq (by
      rw [Real.rpow_natCast,Orbit.weight,← mul_pow]
      rfl)
  have h₂ := Low.cylinder_bound (v := v) f
  let g := e.gauge d k F
  let j := (Model.ball n).val^d * ⟪(v.cylinder f).read v.system,w⟫
  have h₃ : |g| ≤ |g-j|+|j| := by simpa only [sub_add_cancel] using abs_add_le (g-j) j
  have h₄ : |g-j| ≤ ((2:ℝ)^⌈d⌉₊ * Orbit.weight ⌈d⌉₊ n) * ‖F‖ * ‖e.state-w‖ :=
    (gauge_error v hw e hα hr f hk).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul ((mul_le_of_le_one_right
          (Real.rpow_nonneg (Model.ball n).property.le _) hfade).trans h₁)
          h₂ (norm_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) _) hn)) (norm_nonneg _))
  have h₅ : |j| ≤ ((2:ℝ)^⌈d⌉₊ * Orbit.weight ⌈d⌉₊ n) * ‖F‖ * ‖w‖ := by
    dsimp only [j]
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (Model.ball n).property _),mul_assoc]
    exact mul_le_mul h₁ ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) (abs_nonneg _)
      (mul_nonneg (pow_nonneg (by norm_num) _) hn)
  refine (h₃.trans (add_le_add h₄ h₅)).trans ?_
  unfold cost
  calc
    _ = ((2:ℝ)^⌈d⌉₊ * (‖w‖ + ‖e.state-w‖)) * (Orbit.weight ⌈d⌉₊ n * ‖F‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by
      exact mul_nonneg h₀ (norm_nonneg _))) (mul_nonneg hn (norm_nonneg _))

include hw hα hd hr in
private theorem read_limit (x : regular v.fixed) :
    Tendsto (fun k => e.gauge d k x.val) atTop (𝓝 (read v hw x)) := by
  choose F hF using fun n => v.representative (piece x n) (piece_local x n)
  let u (n : ℕ) := cost v e d * price v.fixed ⌈d⌉₊ 2 x.val n
  have hu : Summable u := ((total v.fixed ⌈d⌉₊ 2 le_rfl x).mul_left (cost v e d)).summable
  have ht (n : ℕ) : Tendsto (fun k => e.gauge d k (piece x n).val) atTop
      (𝓝 (read v hw (piece x n))) := by
    rw [read_cylinder v hw (hF n)]
    simp_rw [hF n]
    exact local_limit v hw e hα hd hr (F n)
  have hb (k n : ℕ) : ‖e.gauge d k (piece x n).val‖ ≤ u n := by
    have h := gauge_bound v hw e hα hd hr (F n) k
    rw [← hF n] at h
    simpa only [u,price,Nat.cast_ofNat,← toReal_eLpNorm,← Lp.norm_def] using! h
  have hs := tendsto_tsum_of_dominated_convergence hu ht (.of_forall hb)
  have ha := (piece_absolute x).read (read_controlled v hw)
  rw [piece_sum] at ha
  have hsum := (Summable.of_nonneg_of_le (fun n => norm_nonneg (read v hw (piece x n)))
    (fun n => le_of_tendsto' (ht n).norm (fun k => hb k n)) hu).of_norm
  rw [tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ha] at hs
  exact hs.congr fun k =>
    ((e.gauge d k).hasSum (Meet.Restart.Layer.slice_hasSum v.fixed x)).tsum_eq

include e hα hd hr in
theorem predict_of_exterior (x : regular v.fixed) :
    read v hw (reverse v.estimates x) = ((width m:ℝ)^d)⁻¹ * read v hw x := by
  have ht := ((tendsto_add_atTop_iff_nat 1).mpr (read_limit v hw e hα hd hr x)).const_mul
    ((width m:ℝ)^d)⁻¹
  refine tendsto_nhds_unique (read_limit v hw e hα hd hr _) (ht.congr fun k => ?_)
  have h : 0 < (width m:ℝ) := zero_lt_two.trans v.wide
  have he : e.scale (k+1) = (width m:ℝ) * e.scale k := by
    rw [Low.Exterior.scale,Low.Exterior.scale,pow_succ',mul_left_comm]
  rw [Low.Exterior.gauge_apply,Low.Exterior.gauge_apply,pow_succ,mul_apply_eq_comp,he,
    Real.mul_rpow h.le (e.scale_pos k).le,mul_assoc,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos h d).ne']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
