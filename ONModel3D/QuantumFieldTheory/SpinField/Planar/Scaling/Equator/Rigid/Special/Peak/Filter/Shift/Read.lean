module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Shift.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Shift.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Action.Move
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convergence of a remote lattice derivative in each horizontal
direction, using only the price at the initial wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Shift

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Geometry.Pulse (plane)
open WallFilter.Action (Moves)
open scoped Topology

variable {u : Filter ℕ} {P : Fiber} {C : Frame P u}
    {N q : ℕ → ℕ} {X : ℕ → Observable} {R : ℕ → ℝ} {t U : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : Translation H}
    {j : P.E →ₗᵢ[ℝ] H} {x y : H} {k : Fin 3}

open Stress.Fixed.Construction.Displacement (step stepCost)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Thermal.Exclusion.Detection.Positive.Cross (stepped)
open Thermal.Exclusion.Delete.Exterior (time_order)
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide

theorem self_ratio (hn : Tendsto N u atTop) :
    Tendsto (fun n => (N n:ℝ)/N n) u (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  exact (div_self (Nat.cast_pos.mpr hi : 0 < (N i:ℝ)).ne').symm

private theorem budget (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hs : 11 < t) (hR : Tendsto (fun i => R i / N i) u (𝓝 1))
    (hU : 0 < U) (hx : Priced u N X U)
    (hq : Tendsto (fun i => (q i:ℝ) / N i) u (𝓝 t)) (hk : k ≠ 2) :
    ∃ A : ℝ, ∀ δ > (0:ℝ), ∀ m : ℕ → ℕ, Tendsto (fun i => (m i:ℝ) / N i) u (𝓝 δ) →
      ∀ᶠ i in u, dist (borel (q i) (grad (R i) (X i) k))
        ((R i / m i) • (borel (q i) (slide (m i • step k) (X i)) - borel (q i) (X i))) ≤
        A * δ := by
  obtain ⟨D,hD,hd⟩ := cost_inner ht
  let K := stepCost^2 * (D*U)
  have h₁ : Tendsto (fun i => ((11*N i:ℕ):ℝ)/N i) u (𝓝 11) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_one,mul_div_assoc] using
      (self_ratio hn).const_mul 11
  refine ⟨K+1,fun δ hδ m hm => ?_⟩
  have hl := (hR.mul hm).mul_const K
  have hu : 1*δ*K < (K+1)*δ := by
    rw [show (K+1)*δ = 1*δ*K+δ by ring]
    exact lt_add_of_pos_right _ hδ
  filter_upwards [hx,hn.eventually_ge_atTop 2,(time_order hn h₁ hq hs).1,
    stepped hδ hm,hl.eventually_le_const hu,hR.eventually_const_lt one_pos] with i hi hN hq' hm' hK hpos
  have hp : 0 < R i := by
    by_contra! h
    exact hpos.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
  have hw := (Shell.mirror_le_prediction_bounded NonGaussian.Threshold.free_at_chi
    (show 0 < N i by omega) hD (hd _ hN) hi.1 hi.2.1 (show 8*N i < 9*N i by omega)).trans
    (mul_le_mul_of_nonneg_left hi.2.2 hD.le)
  exact (secant hk (by omega : 0 < N i) hi.1 hi.2.1 hq'.le (mul_pos hD hU).le hw hp.le hm').trans hK

theorem read [CompleteSpace P.E] (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hs : 11 < t) (hR : Tendsto (fun i => R i / N i) u (𝓝 1))
    (hU : 0 < U) (hx : Priced u N X U) (hsli : Sliding C N j M)
    (hk : k ≠ 2) (hy : Width.Reading C N j X t x)
    (hd : Moves M (plane (tangent k)) x y) :
    Width.Reading C N j (fun n => grad (R n) (X n) k) t y := by
  have hz (δ : ℝ) (hδ : 0 < δ) := hsli.read hk hδ (hx.mono fun _ h => h.1) hy
  have hl : Tendsto (fun δ : ℝ => δ⁻¹ • (M.op (δ • plane (tangent k)) x - x))
      (𝓝[>] 0) (𝓝 y) := by
    unfold Moves at hd
    simpa only [zero_add,zero_smul,M.zero,one_apply_eq_self] using hd.tendsto_slope_zero_right
  obtain ⟨x₀,hx₀,hv⟩ := hy
  have hmem : y ∈ range j := by
    refine j.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨_,_,w,hw,_⟩ := hz δ hδ
    exact ⟨δ⁻¹ • (w-x₀),by rw [map_smul,map_sub,hw,hx₀]⟩
  obtain ⟨z,hj⟩ := hmem
  refine ⟨z,hj,fun q hq => ?_⟩
  obtain ⟨A,hA⟩ := budget ht hn hs hR hU hx hq hk
  have hm : Tendsto (fun δ => A * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h₀ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using h₀.const_mul A
  have hnear := hm.add (hl.dist (tendsto_const_nhds (x := y)))
  rw [dist_self,zero_add] at hnear
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,he'⟩ := (Eventually.and
    (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin)
    (hnear.eventually_lt_const he)).exists
  obtain ⟨m,hmt,w,hw,hw'⟩ := hz δ hδ
  have hc : Tendsto (fun i => R i / m i) u (𝓝 δ⁻¹) := by
    have ha := hR.div hmt hδ.ne'
    rw [one_div] at ha
    refine ha.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact div_div_div_cancel_right₀ (by positivity) _ _
  have hu := (Source.secant_distance (hw' _ hq) (hv _ hq) hc z).const_add (A*δ)
  rw [← j.isometry.dist_eq,map_smul,map_sub,hw,hx₀,hj] at hu
  filter_upwards [hA δ hδ m hmt,hu.eventually_lt_const he'] with i hi hi'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact (dist_triangle _ _ _).trans_lt ((add_le_add hi le_rfl).trans_lt hi')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Shift
end
