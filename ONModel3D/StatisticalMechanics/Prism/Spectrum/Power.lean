module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Holomorphic dependence of spectral powers on the right half-plane,
ising-ii/prism/layer.md, lines 43–59 and sampling.md, lines 18–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter Metric
open scoped Topology

/-- The power function on the unit interval, set to zero outside the right half-plane. -/
def cpow (z : ℂ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  if hz : 0 < z.re then
    ⟨fun x => (x.val : ℂ) ^ z, continuous_iff_continuousAt.mpr fun x =>
      (Complex.continuousAt_cpow_const_of_re_pos (z := (x.val : ℂ))
        (.inl x.property.1) hz).comp_of_eq
          (Complex.continuous_ofReal.comp continuous_subtypeVal).continuousAt rfl⟩
  else 0

theorem cpow_apply {z : ℂ} (hz : 0 < z.re) (x : Set.Icc (0 : ℝ) 1) :
    cpow z x = (x.val : ℂ) ^ z := by
  rw [cpow, dite_eq_left hz]
  rfl

private theorem continuousOn_cpow : ContinuousOn cpow {z : ℂ | 0 < z.re} := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  let p (q : ℂ × Set.Icc (0 : ℝ) 1) := (q.2.val, q.1)
  have hp : Continuous p := (continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst
  refine ContinuousOn.congr (f := fun q : ℂ × Set.Icc (0 : ℝ) 1 => (q.2.val : ℂ) ^ q.1) ?_
    (fun q hq => cpow_apply hq.1 q.2)
  intro q hq
  exact ((Complex.continuousAt_ofReal_cpow q.2.val q.1 (.inl hq.1)).comp_of_eq
    (hp.continuousAt (x := q)) rfl).continuousWithinAt

private theorem circle_eval {F : ℂ → C(Set.Icc (0 : ℝ) 1, ℂ)} {z : ℂ} {R : ℝ}
    (hF : CircleIntegrable F z R) (x : Set.Icc (0 : ℝ) 1) :
    (∮ w in C(z, R), F w) x = ∮ w in C(z, R), F w x :=
  ((ContinuousMap.evalCLM ℂ x).intervalIntegral_comp_comm hF.out).symm

theorem differentiableAt_cpow {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ cpow z := by
  obtain ⟨R, hR, hsub⟩ : ∃ R > 0, closedBall z R ⊆ {w : ℂ | 0 < w.re} :=
    nhds_basis_closedBall.mem_iff.mp (Complex.continuous_re.continuousAt (lt_mem_nhds hz))
  have hi : CircleIntegrable cpow z R :=
    (continuousOn_cpow.mono (sphere_subset_closedBall.trans hsub)).circleIntegrable hR.le
  have hn (w : ℂ) (hw : w ∈ ball z R) : w ∉ sphere z |R| := by
    rw [abs_of_pos hR]
    exact (mem_ball.mp hw).ne
  -- The scalar Cauchy formula at every evaluation recovers the continuous map.
  have hd := Complex.hasDerivAt_circleIntegral_sub_inv_smul hi (hn z (mem_ball_self hR))
  refine (hd.differentiableAt.const_smul
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds z hR] with w hw
  have hj : CircleIntegrable (fun u => (u - w)⁻¹ • cpow u) z R := by
    simpa only [zpow_neg_one] using hi.sub_zpow_smul (-1) (hn w hw)
  ext x
  have hp : DifferentiableOn ℂ (fun u => cpow u x) (closedBall z R) := by
    have hne (u : ℂ) (hu : u ∈ closedBall z R) : u ≠ 0 := by
      have hu' : 0 < u.re := hsub hu
      exact fun he => hu'.ne' (by rw [he, Complex.zero_re])
    exact (differentiableOn_id.const_cpow (c := (x.val : ℂ)) (.inr hne)).congr
      (fun u hu => cpow_apply (hsub hu) x)
  rw [Pi.smul_apply, ContinuousMap.smul_apply, circle_eval hj]
  have hc := (hp.mono closure_ball_subset_closedBall).diffContOnCl
  exact (hc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
