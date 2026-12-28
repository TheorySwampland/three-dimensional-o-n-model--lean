module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Estimate
import Mathlib.Tactic.Linarith

/-! Local L¹ convergence of the radial deficit on every magnetic
realization, with fixed angles taken before the small-angle limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

namespace Radial

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}
  {T : Secant ν S p δ} {G : ℕ → ℝ → ℝ}
  {L g : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {b : ℕ → ℝ} {B D K H E : ℝ}

open Window (arm arm_tendsto)

/-- At every fixed band, compare with a sufficiently small polygon
angle. Only after fixing that angle do we choose a short arm. -/
theorem Estimate.reverse (h : Estimate L X g b B) (hlat : T.lattice = sample L X) :
    Reverse T (g ∘ b) t := by
  intro a ε hε
  obtain ⟨C, hc⟩ := h.polygon a
  have hl : Tendsto (fun k : ℕ => Real.pi / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => C * Real.sqrt (Real.pi / k)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hl).const_mul C
  refine .of_forall fun j => ?_
  obtain ⟨k, hk, hv, hle, hk₀⟩ := (hc.and ((hs.eventually_le_const hε).and
    ((hl.eventually_le_const (h.aperture.valid j).1).and (eventually_gt_atTop 0)))).exists
  have hpos := div_pos Real.pi_pos (Nat.cast_pos.mpr hk₀ : (0 : ℝ) < k)
  have hvalid : Real.pi / k ∈ Ioc (0 : ℝ) B := ⟨hpos, hle.trans (h.aperture.valid j).2⟩
  apply Eventually.frequently
  filter_upwards [(arm_tendsto.mono_right nhdsWithin_le_nhds).eventually_le_const
    (pow_pos hpos 8)] with n hn
  refine .of_forall fun i => ?_
  rw [row_eq hlat]
  exact (signed_mono (h.arm _ (arm_mem n) _ _) (h.radial _ (h.aperture.valid j) _ _)
    (h.radial _ hvalid _ _) (fun s => h.order (t i + s) hvalid (h.aperture.valid j) hle)).trans
      ((hk _ _ (arm_mem n).1 hn).trans hv)

/-- Discard the sign in the local comparison without requiring
pointwise convergence of the radial readings. -/
theorem of_comparisons (h : Lower T G t) (hr : Reverse T G t)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : T.Budget)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P)) :
    Radial G t (fun s => δ (Orbit.timeAct p s P)) := by
  have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hP : P ∈ clusterLaws ν S p := ⟨_, hv, hl⟩
  intro a
  have hf := T.orbit_integrable hν hS hp hT hP (a + 1)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by linarith only [hε]
  filter_upwards [hr.upper h hν hS hp hT ht hl a he,
    (h.vanish hν hS hp hT ht hl (a + 1)).eventually_lt_const he] with z hu hn
  have hnonneg (f : ℝ → ℝ) : 0 ≤ mass a f := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg _)]
  exact (mass_le hf (h.radial z.1 z.2 _)).trans_lt (by linarith only [hu, hn])

theorem Estimate.limit (h : Estimate L X g b B) (hlat : T.lattice = sample L X)
    (hL : Window.Pulse.Lattice L X D K H E)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : T.Budget)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P)) :
    Radial (g ∘ b) t (fun s => δ (Orbit.timeAct p s P)) :=
  of_comparisons (h.lower hlat hL ht) (h.reverse hlat) hν hS hp hT ht hl

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
