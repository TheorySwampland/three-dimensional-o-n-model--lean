module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A moving closed half-space. Its boundary is null for a nonzero
normal, which gives joint continuity of its integral against any
integrable density on the current body. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {v : E} {b : ℝ} {f : E → ℝ}

def half (v : E) (b : ℝ) := {x : E | ⟪v,x⟫_ℝ ≤ b}

def cut (K : Set E) (v : E) (b : ℝ) := K ∩ half v b

theorem closed_half (v : E) (b : ℝ) : IsClosed (half v b) :=
  isClosed_le (innerSL ℝ v).continuous continuous_const

theorem compact_cut (hk : IsCompact K) (v : E) (b : ℝ) : IsCompact (cut K v b) :=
  hk.inter_right (closed_half v b)

theorem convex_cut (hk : Convex ℝ K) (v : E) (b : ℝ) : Convex ℝ (cut K v b) :=
  hk.inter (convex_halfSpace_le (innerSL ℝ v).isLinear b)

theorem mem_cut_neg (x : E) : x ∈ cut K (-v) (-b) ↔ x ∈ K ∧ b ≤ ⟪v,x⟫_ℝ := by
  simp [cut,half]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_inner_ne (hv : v ≠ 0) (b : ℝ) : ∀ᵐ x ∂volume, ⟪v,x⟫_ℝ ≠ b := by
  let H : AffineSubspace ℝ E :=
    ⟨{x | ⟪v,x⟫_ℝ = b},by
      intro c x y z hx hy hz
      change ⟪v,c • (x-y) + z⟫_ℝ = b
      rw [inner_add_right,inner_smul_right,inner_sub_right,
        show ⟪v,x⟫_ℝ = b from hx,show ⟪v,y⟫_ℝ = b from hy,show ⟪v,z⟫_ℝ = b from hz]
      ring⟩
  have hn : H ≠ ⊤ := by
    intro h
    have hx (x : E) : ⟪v,x⟫_ℝ = b := show x ∈ H by rw [h]; exact AffineSubspace.mem_top _ _ _
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have h0 := hx 0
    rw [inner_zero_right] at h0
    exact hp.ne (h0.trans ((hx v).symm.trans (real_inner_self_eq_norm_sq _)))
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact Measure.addHaar_affineSubspace volume H hn

theorem integral_cut_add (hv : v ≠ 0) (b : ℝ) (hf : IntegrableOn f K) :
    (∫ x in cut K v b, f x) + (∫ x in cut K (-v) (-b), f x) = ∫ x in K, f x := by
  have hl := (closed_half v b).measurableSet
  have hr := (closed_half (-v) (-b)).measurableSet
  rw [cut,cut,← setIntegral_indicator hl,← setIntegral_indicator hr,
    ← integral_add (hf.indicator hl) (hf.indicator hr)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_inner_ne hv b)] with x hx
  rcases hx.lt_or_gt with h|h <;> simp [half,h.le,h.not_ge]

theorem volume_cut_add (hv : v ≠ 0) (b : ℝ) (hk : IsCompact K) :
    volume.real (cut K v b) + volume.real (cut K (-v) (-b)) = volume.real K := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using integral_cut_add hv b
    (integrableOn_const (C := (1 : ℝ)) (μ := volume) hk.measure_lt_top.ne)

theorem continuousAt_cut (hv : v ≠ 0) (b : ℝ) (hf : IntegrableOn f K) :
    ContinuousAt (fun p : E × ℝ => ∫ x in cut K p.1 p.2, f x) (v,b) := by
  have h (p : E × ℝ) : MeasurableSet (half p.1 p.2) := (closed_half _ _).measurableSet
  have he (p : E × ℝ) :
      (∫ x in cut K p.1 p.2, f x) = ∫ x in K, (half p.1 p.2).indicator f x :=
    (setIntegral_indicator (h p)).symm
  have hi : Integrable f (volume.restrict K) := hf
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall (fun p => (hi.indicator (h p)).aestronglyMeasurable))
    _ hi.norm
  · filter_upwards [ae_restrict_of_ae (ae_inner_ne hv b)] with x hx
    have hc : Continuous (fun p : E × ℝ => ⟪p.1,x⟫_ℝ) := continuous_fst.inner continuous_const
    apply tendsto_const_nhds.congr'
    rcases hx.lt_or_gt with hlt|hlt
    · filter_upwards [hc.continuousAt.eventually_lt continuous_snd.continuousAt hlt] with p hp
      exact (indicator_of_mem (show x ∈ half v b from hlt.le) f).trans
        (indicator_of_mem (show x ∈ half p.1 p.2 from hp.le) f).symm
    · filter_upwards [continuous_snd.continuousAt.eventually_lt hc.continuousAt hlt] with p hp
      exact (indicator_of_notMem (show x ∉ half v b from hlt.not_ge) f).trans
        (indicator_of_notMem (show x ∉ half p.1 p.2 from hp.not_ge) f).symm
  · exact Eventually.of_forall fun p => Eventually.of_forall fun x => by
      by_cases hh : x ∈ half p.1 p.2 <;> simp [hh]

theorem continuousAt_volume_cut (hv : v ≠ 0) (b : ℝ) (hk : IsCompact K) :
    ContinuousAt (fun p : E × ℝ => volume.real (cut K p.1 p.2)) (v,b) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using continuousAt_cut hv b
    (integrableOn_const (C := (1 : ℝ)) (μ := volume) hk.measure_lt_top.ne)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
