module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! At energy three the reading on a sphere has the cubic bound and the
covariance has the sixth power. The same outer report and reflected
plane exclude a zero root gradient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer band Setup.high_bound)
open Letter.Packet.Field.Plane (lift lift_norm partialSum Energy sixth pair Affordable)
open Annulus.Symmetry (mem_eigen)
open LocalTest (regular)
open NonGaussian (betaChi)
open Meet.Restart.Layer (gradient region)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ}

theorem Leading.cubic (h : Leading v x 3 z) (he : Outer v)
    {f : ∀ N : ℕ, (↥(box N) → A) → ℝ}
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N)) :
    ∃ C ≥ (0:ℝ), ∀ N : ℕ, ‖(v.cylinder (f N)).read v.system‖ ≤ C / ((N:ℝ)+1)^3 := by
  let := v.system.finite 3
  obtain ⟨B,hB⟩ := (h.low_sharp he hf).norm.bddAbove_range
  obtain ⟨C,hC,hh⟩ := Setup.high_bound (v := v) x
  let X (N : ℕ) := (v.cylinder (f N)).read v.system
  let P := (band Q Δ).starProjection
  refine ⟨max B 0 + C,by positivity,fun N => ?_⟩
  have hN : (0:ℝ) < ((N:ℝ)+1)^3 := by positivity
  have h₁ : ((N:ℝ)+1)^3 * ‖X N - P (X N)‖ ≤ C :=
    hh N (f N) (by rw [← hf N,partialSum,Submodule.coe_sum])
  have h₂ : ((N:ℝ)+1)^3 * ‖P (X N)‖ ≤ max B 0 := by
    have h₃ : ‖(Model.ball N).val^(3:ℝ) • P (X N)‖ ≤ B := hB ⟨N,rfl⟩
    have h₄ : (Model.ball N).val^(3:ℝ) = 8*((N:ℝ)+1)^3 := by
      rw [Real.rpow_ofNat]
      change (2*((N:ℝ)+1))^3 = _
      ring
    rw [h₄,norm_smul,Real.norm_of_nonneg (by positivity)] at h₃
    refine le_trans ?_ (h₃.trans (le_max_left _ _))
    have h₅ : 0 ≤ ((N:ℝ)+1)^3 * ‖P (X N)‖ := by positivity
    linarith only [h₅]
  rw [le_div_iff₀' hN]
  have h₃ : ‖X N‖ ≤ ‖X N - P (X N)‖ + ‖P (X N)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (X N - P (X N)) (P (X N))
  refine (mul_le_mul_of_nonneg_left h₃ hN.le).trans ?_
  rw [mul_add]
  linarith only [h₁,h₂]

theorem Leading.zero_top (h : Leading v x 3 z) (he : Outer v) (hj : Joint Q)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : Affordable v x := by
  obtain ⟨f,hf⟩ := table v x
  obtain ⟨C,hC,hc⟩ := h.cubic he hf
  have hE : Energy v x C := ⟨hC,fun N => ⟨f N,hf N,hc N⟩⟩
  obtain ⟨D,hD,hd⟩ := sixth v hE
  refine Field.Plane.affordable v ?_ hD hd
  have hs : Summable (fun i => |pair v x x i|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => (hd i).trans_eq ?_)
      ((Susceptibility.lattice_sum (p := 6) (by norm_num)).mul_left D)
    rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,div_eq_mul_inv]
  let T := ∑' i, |pair v x x i|
  have hT : 0 ≤ T := tsum_nonneg fun _ => abs_nonneg _
  let B := 512*C*Real.sqrt (8*T)
  have hl : Tendsto (fun M : ℕ => B/((M:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hg : Tendsto (fun M => ⟪screen (v := v) hj f M,
      lift v (region v.fixed v.homogeneous x M).val⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M => ?_) hl
    have h₁ : ‖screen (v := v) hj f M‖ ≤ 512*C/((M:ℝ)+1)^3 := by
      rw [screen,LinearIsometry.norm_map]
      refine (hc (M/8)).trans ?_
      have hq : (M:ℝ)+1 ≤ 8*(((M/8:ℕ):ℝ)+1) := by
        exact_mod_cast (show M+1 ≤ 8*(M/8+1) by omega)
      have hw := pow_le_pow_left₀ (by positivity) hq 3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_left hw hC).trans_eq ?_
      ring
    have h₂ : ‖(region v.fixed v.homogeneous x M).val‖ ≤ Real.sqrt (8*T) * ((M:ℝ)+1)^2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      refine (region_norm v x M).trans ?_
      refine (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => abs_nonneg _)
        (by positivity)).trans ?_
      have h₃ : ((M:ℝ)+1)^3 ≤ (((M:ℝ)+1)^2)^2 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg M)) (by norm_num)
      have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 8*T by positivity)
      linarith only [h₄]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul h₁ ((lift_norm v _).trans h₂)
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    unfold B
    field_simp
  have hh := (balance hj hz hf).add hg
  rw [add_zero] at hh
  have hk : Tendsto (fun M => ∑ i ∈ box M, pair v x x i) atTop (𝓝 0) := by
    refine hh.congr fun M => ?_
    rw [sub_add_cancel,region_pair]
  have ht := hs.of_abs.hasSum
  rwa [tendsto_nhds_unique (ht.comp boxes) hk] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
