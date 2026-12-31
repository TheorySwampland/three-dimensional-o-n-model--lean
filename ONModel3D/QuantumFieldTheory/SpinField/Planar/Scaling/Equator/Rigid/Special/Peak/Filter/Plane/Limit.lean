module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Graph
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Averaging in a small parameter ball preserves the first derivative
of a smooth orbit up to any prescribed error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane.Limit

open Filter MeasureTheory Set
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {K : Set Parameter} {f : Parameter → ℝ} {ε δ : ℝ}

def jet (w : Parameter → H) := (w 0,fderiv ℝ w 0)

private theorem close (hk : IsCompact K) (hf : Continuous f) (hp : ∀ z, 0 ≤ f z)
    (hm : ∫ z in K, f z = 1) {w : Parameter → H} (hw : ContinuousOn w K)
    (h : ∀ z ∈ K, dist (w z) (w 0) < ε) :
    dist (∫ z in K, f z • w z) (w 0) ≤ ε := by
  have hi : IntegrableOn f K := hf.continuousOn.integrableOn_compact hk
  have hj : IntegrableOn (fun z => f z • w z) K :=
    (hf.continuousOn.smul hw).integrableOn_compact hk
  have ha : ∫ z in K, f z • w 0 = w 0 := by rw [integral_smul_const,hm,one_smul]
  rw [dist_eq_norm,← ha,← integral_sub hj (hi.smul_const _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : ∀ᵐ z ∂volume.restrict K, ‖f z • w z - f z • w 0‖ ≤ f z * ε := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hp z),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (h _ hz).le (hp z)
  refine (integral_mono_ae (hj.sub (hi.smul_const (w 0))).norm
    (hi.mul_const ε) hb).trans_eq ?_
  rw [integral_mul_const,hm,one_mul]

/-- A normalized smooth average in the second variable approximates the
value and the full first derivative in the first variable. -/
theorem approximate {F : Parameter → Parameter → H}
    (hs : ContDiffAt ℝ 1 F.uncurry (0,0)) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ f : Parameter → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ z, f z ≠ 0 → z ∈ Metric.ball 0 δ) ∧
      let w := fun z => ∫ q, f q • F z q
      DifferentiableAt ℝ w 0 ∧ dist (jet w) (jet fun z => F z 0) < ε := by
  have he := hs.eventually (by simp)
  obtain ⟨r,hr,hD⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  let D : Set Parameter := Metric.closedBall 0 r
  have h₀ : (0:Parameter) ∈ D := Metric.mem_closedBall_self hr.le
  have hu (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ContDiffAt ℝ 1 F.uncurry (x,y) := by
    apply hD
    rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨hx,hy⟩
  let L (q : Parameter) := (fderiv ℝ F.uncurry (0,q)).comp
    (ContinuousLinearMap.inl ℝ Parameter Parameter)
  have hL (q) (hq : q ∈ D) : HasFDerivAt (fun x => F x q) (L q) 0 :=
    ((hu _ h₀ q hq).differentiableAt one_ne_zero).hasFDerivAt.comp
      (f := fun x => (x,q)) 0 (hasFDerivAt_prodMk_left 0 q)
  have hc (q) (hq : q ∈ D) : ContinuousAt (F 0) q :=
    (hu _ h₀ q hq).continuousAt.comp (f := fun y => (0,y))
      (continuous_const.prodMk continuous_id).continuousAt
  have hc' (q) (hq : q ∈ D) : ContinuousAt L q := by
    have hn : ContDiffAt ℝ 0 (fderiv ℝ F.uncurry) (0,q) :=
      (hu _ h₀ q hq).fderiv_right (by simp)
    exact (hn.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inl ℝ Parameter Parameter)))
      |>.continuousAt.comp (f := fun y => (0,y)) (continuous_const.prodMk continuous_id).continuousAt
  have hm (q) (hq : q ∈ D) : ContinuousAt (fun z => (F 0 z,L z)) q :=
    (hc q hq).prodMk (hc' q hq)
  obtain ⟨a,ha,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hm _ h₀).eventually (Metric.ball_mem_nhds (F 0 0,L 0) (half_pos hε)))
  let R := min a (min r δ)
  have hR : 0 < R := lt_min ha (lt_min hr hδ)
  let K := Metric.closedBall (0:Parameter) R
  have hk : IsCompact K := isCompact_closedBall _ _
  have hk' : K ⊆ D := Metric.closedBall_subset_closedBall
    ((min_le_right ..).trans (min_le_left ..))
  have hb' (z) (hz : z ∈ K) :
      dist (F 0 z) (F 0 0) < ε/2 ∧ dist (L z) (L 0) < ε/2 := by
    have h := hb (Metric.closedBall_subset_closedBall (show R ≤ a from min_le_left ..) hz)
    rw [Prod.dist_eq,max_lt_iff] at h
    exact h
  let φ : ContDiffBump (0 : Parameter) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  let f := φ.normed volume
  have hf : ContDiff ℝ ∞ f := φ.contDiff_normed
  have hf' (z : Parameter) (hz : f z ≠ 0) : z ∈ Metric.ball 0 R := by
    change z ∈ Function.support f at hz
    rw [φ.support_normed_eq] at hz
    exact hz
  have hzero {z} (hz : z ∉ K) : f z = 0 := by
    by_contra hn
    exact hz (Metric.ball_subset_closedBall (hf' z hn))
  have hmass : ∫ z in K, f z = 1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hz => hzero hz)).trans φ.integral_normed
  let w := fun x => ∫ z, f z • F x z
  have hw : w = fun x => ∫ z in K, f z • F x z := by
    funext x
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [hzero hz,zero_smul])).symm
  have hder : HasFDerivAt w (∫ z in K, f z • L z) 0 := by
    rw [hw]
    have hG : ContDiffOn ℝ 1 (Function.uncurry fun x z => f z • F x z) (D ×ˢ K) :=
      (hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞) |>.comp contDiff_snd).contDiffOn.smul
        (show ContDiffOn ℝ 1 F.uncurry (D ×ˢ K) from
          fun p hp => (hu _ hp.1 _ (hk' hp.2)).contDiffWithinAt)
    have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (s := K) (Metric.closedBall_mem_nhds 0 hr)
      hk hk.measure_lt_top.ne (Subset.refl _) hG
    convert hd using 1
    exact setIntegral_congr_fun hk.measurableSet fun z hz => ((hL z (hk' hz)).const_smul (f z)).fderiv.symm
  refine ⟨f,hf,φ.hasCompactSupport_normed,
    fun z hz => Metric.ball_subset_ball ((min_le_right ..).trans (min_le_right ..)) (hf' z hz),
    hder.differentiableAt,?_⟩
  change dist (jet w) _ < ε
  rw [jet,jet,Prod.dist_eq,max_lt_iff,hder.fderiv,(hL 0 h₀).fderiv]
  refine ⟨?_,?_⟩
  · rw [hw]
    exact (close hk hf.continuous φ.nonneg_normed hmass (fun z hz =>
      (hc z (hk' hz)).continuousWithinAt) (fun z hz => (hb' z hz).1)).trans_lt
        (half_lt_self hε)
  exact (close hk hf.continuous φ.nonneg_normed hmass (fun z hz =>
    (hc' z (hk' hz)).continuousWithinAt) (fun z hz => (hb' z hz).2)).trans_lt
      (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane.Limit
end
