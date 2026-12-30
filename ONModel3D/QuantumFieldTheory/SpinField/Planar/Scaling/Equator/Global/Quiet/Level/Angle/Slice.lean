module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Interior

/-! The integral kernel in a heat gap is determined by its sharp plane
limits. The same bound at one fixed spatial scale controls every average
in the time direction at that scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.HeatGap

open Critical Filter MeasureTheory Set
open Critical.Rotation (Plane)
open QFTInfra.Foundation
open Rigid.Special.Axis Rigid.Special.Axis.Margin Rigid.Special.Axis.Probe
open Rigid.Special.Axis.MagneticNet (independentSlab)
open UniqueCFT.GNS.Spectrum.Wick (packetTest packetTest_motion)
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {m : ℕ} {s : ℝ} (g : HeatGap s) (ψ : Test 2 m) (L : Test 2 (m+1) →L[ℂ] ℂ)

/-- Reading at time t with the two heat intervals complementary. -/
def slice (b : Mark hm) (t : ℝ) : ℂ := L (packetTest b.plate 0 0 (g.cut t) (s - g.cut t) ψ)

theorem slice_continuous (b : Mark hm) : Continuous (g.slice ψ L b) :=
  L.continuous.comp (continuous_iff_continuousAt.mpr fun t =>
    packetTest_motion b.plate ψ continuousAt_const continuousAt_const g.cut_continuous.continuousAt
      (continuousAt_const.sub g.cut_continuous.continuousAt) (g.pos t) (g.gap t))

theorem slab_integral (T : Traces hm) (i : Fin 2) (n k : ℕ) (a : ℝ) (y : Plane) :
    g.functional ψ L (swapTest (independentSlab n k a y)) =
      ∫ t in Ioc g.a g.b, slabTime n (t-a) • g.slice ψ L (traceMark T i k y) t := by
  rw [traceMark_slab T i,g.functional_eq,intervalIntegral.integral_of_le g.ordered]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [g.curve_factor,Mark.atTime_temporal,Mark.atTime_plate,map_smul,Complex.coe_smul,slice]

theorem slab_limit (T : Traces hm) (i : Fin 2) (k : ℕ) {a : ℝ} (ha : a ∈ Ioo g.a g.b) (y : Plane) :
    Tendsto (fun n => g.functional ψ L (swapTest (independentSlab n k a y)))
      atTop (𝓝 (g.slice ψ L (traceMark T i k y) a)) := by
  let D := g.slice ψ L (traceMark T i k y)
  have hc : Continuous D := g.slice_continuous ψ L _
  have ht := slab_tendsto (hc.comp (continuous_id.add (continuous_const (y := a))))
  change Tendsto (fun n => ∫ t : ℝ, slabTime n t • D (t+a)) atTop (𝓝 (D (0+a))) at ht
  rw [zero_add] at ht
  let ε := min (a-g.a) (g.b-a)
  have hε : 0 < ε := lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2)
  refine ht.congr' ?_
  filter_upwards [slabTime_shrinks ε hε] with n hn
  rw [g.slab_integral ψ L T i]
  have he : (∫ t : ℝ, slabTime n t • D (t+a)) = ∫ t : ℝ, slabTime n (t-a) • D t := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (fun t => slabTime n (t-a) • D t) a
  refine he.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  have hz : t-a ∉ tsupport (slabTime n) := by
    intro h
    have hu : |t-a| < ε := by simpa [Metric.mem_ball,Real.dist_eq] using hn h
    apply ht
    have h₁ := (abs_lt.mp (hu.trans_le (min_le_left _ _))).1
    have h₂ := (abs_lt.mp (hu.trans_le (min_le_right _ _))).2
    constructor <;> linarith only [h₁,h₂]
  rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]

theorem slab_bound (T : Traces hm) (i : Fin 2) (n k : ℕ) (a : ℝ) (y : Plane) {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ t ∈ Icc g.a g.b, ‖g.slice ψ L (traceMark T i k y) t‖ ≤ B) :
    ‖g.functional ψ L (swapTest (independentSlab n k a y))‖ ≤ B := by
  rw [g.slab_integral ψ L T i]
  let e : Letter := ⟨i,n,a,y⟩
  have hi : Integrable (fun t => e.temporal t * B) volume :=
    (e.temporal_smooth.continuous.integrable_of_hasCompactSupport e.temporal_compact).mul_const _
  refine le_trans (norm_integral_le_of_norm_le hi.integrableOn ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_smul,Real.norm_of_nonneg (slabTime_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (h t (Ioc_subset_Icc_self ht)) (slabTime_nonneg _ _)
  · refine (setIntegral_le_integral hi (.of_forall fun t => mul_nonneg (e.temporal_nonneg t) hb)).trans_eq ?_
    rw [integral_mul_const,e.temporal_mass,one_mul]

/-- The sharp readings determine the functional on every interior test. -/
theorem of_slabs (T : Traces hm) (i : Fin 2) (P : RealTest →L[ℝ] ℂ)
    (hp : ∀ (k : ℕ) (t : ℝ), t ∈ Icc g.a g.b → ∀ y : Plane,
      Tendsto (fun n => P (independentSlab n k t y)) atTop (𝓝 (g.slice ψ L (traceMark T i k y) t)))
    (hb : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n t y, ‖P (independentSlab n k t y)‖ ≤ B)
    {f : RealTest} (hf : HasCompactSupport ⇑f) (hi : g.Inside f) :
    P (swapTest f) = g.functional ψ L f := by
  let R := P - (g.functional ψ L).comp swapTest
  have hl (k t) (ht : t ∈ Ioo g.a g.b) (y : Plane) :
      Tendsto (fun n => R (independentSlab n k t y)) atTop (𝓝 0) := by
    have h := (hp k t (Ioo_subset_Icc_self ht) y).sub (g.slab_limit ψ L T i k ht y)
    rwa [sub_self] at h
  have hR : R (swapTest f) = 0 := by
    refine slabs_ext (swapTest_compact hf) hi.swap R hl fun k => ?_
    obtain ⟨B,hB,hb'⟩ := hb k
    refine ⟨B+B,fun n t _ y => ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hb' n t y)
      (g.slab_bound ψ L T i n k t y hB fun u hu =>
        le_of_tendsto (hp k u hu y).norm (.of_forall fun j => hb' j u y)))
  change P (swapTest f) - g.functional ψ L (swapTest (swapTest f)) = 0 at hR
  rwa [swapTest_swapTest,sub_eq_zero] at hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.HeatGap
