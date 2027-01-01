module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Contraction

/-! Spatial integrability of all three moving directions and
of the exact boundary term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Transport (Velocity)
open Equator.Quiet.Profile.Transport.Ward (variation variation_eq special special_weight special_value)
open Equator.Quiet.Profile (gain)
open Source.Insertion (driveTest drive continuous_codim gain_hasDerivAt_exp)

variable {F : Frame} {W L : Point 2 → ℝ}

theorem continuous_gain (hν : IsFreeBoundaryState betaChi F.ν) (hL : Continuous L) :
    Continuous (fun y => gain F.ν F.t (exp (L y))) :=
  (continuous_iff_continuousAt.mpr fun r => (gain_hasDerivAt_exp hν F.t r).continuousAt).comp hL

theorem edge_data (hν : IsFreeBoundaryState betaChi F.ν)
    (hW : ContDiff ℝ 1 W) (hk : HasCompactSupport W) (hL : Continuous L)
    (c : Point 2) : Measurable (edge F W L c) ∧ Integrable (edge F W L c) := by
  have hv : Continuous (fun y => speed c y) := by
    simp only [speed,scale,dotProduct,sqLength]
    fun_prop
  have hc : Continuous (edge F W L c) :=
    ((hW.continuous_fderiv (by simp)).clm_apply hv).mul (continuous_gain hν hL)
  refine ⟨hc.measurable,hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hk fun y hy => ?_)⟩
  exact by_contra fun he => hy (by simp [edge,fderiv_of_notMem_tsupport ℝ he])

theorem integrable_special (hν : IsFreeBoundaryState betaChi F.ν)
    (hW : ContDiff ℝ 1 W) (hk : HasCompactSupport W) (hL : ContDiff ℝ 1 L) (i : Fin 3) :
    Integrable (Equator.Quiet.Profile.Transport.Ward.variation F (special i) (F.source W L) L) := by
  have hv : Continuous (fun y => (special i).value y) := by
    rw [continuous_pi_iff]; intro j
    simp only [special_value,Velocity.quadratic]
    split_ifs
    all_goals fun_prop
  have hw : Continuous (fun y => (special i).weight y) := by
    simp only [special_weight]
    fun_prop
  have hg := continuous_gain hν hL.continuous
  have hc : Continuous (drive F (F.source W L) L) :=
    ((continuous_codim hν).comp (continuous_const.add hL.continuous)).neg.mul
      (hW.continuous.mul hg)
  have ha : Continuous (Equator.Quiet.Profile.Transport.Ward.variation F (special i) (F.source W L) L) := by
    refine ((hc.mul (hw.sub ((hL.continuous_fderiv (by simp)).clm_apply hv))).sub
      (((hW.continuous_fderiv (by simp)).clm_apply hv).mul hg)).congr fun y => ?_
    exact (variation_eq hν (hW.differentiable (by simp) y) (hL.differentiable (by simp) y) _).symm
  refine ha.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hk fun y hy => ?_)
  by_contra he
  apply hy
  rw [variation_eq hν (hW.differentiable (by simp) y) (hL.differentiable (by simp) y)]
  simp [Source.Insertion.drive,Frame.source,image_eq_zero_of_notMem_tsupport he,fderiv_of_notMem_tsupport ℝ he]

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
