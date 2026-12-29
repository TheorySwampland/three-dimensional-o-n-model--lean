module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Frame
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Testing a smooth current against the elementary divergence-free
variations gives a pointwise vanishing curl on its regular set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped ContDiff

private theorem integrable_of_local_support {U : Set (Point 2)} {f g : Point 2 → ℝ}
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) (hf : ContinuousOn f U)
    (hsub : tsupport f ⊆ tsupport g) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset ((subset_tsupport f).trans hsub)).mp
    ((hf.mono hs).integrableOn_compact hc)

theorem curl_free_of_tests {U : Set (Point 2)} (hU : IsOpen U) {V : Point 2 → Point 2}
    (hV : ∀ j, ContDiffOn ℝ 1 (fun x => V x j) U)
    (htest : ∀ (g : Point 2 → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∀ i j,
        (∫ x, (V x j * fderiv ℝ g x (Rotation.axis i) -
          V x i * fderiv ℝ g x (Rotation.axis j))) = 0)
    {x : Point 2} (hx : x ∈ U) (i j : Fin 3) :
    fderiv ℝ (fun z => V z j) x (Rotation.axis i) =
      fderiv ℝ (fun z => V z i) x (Rotation.axis j) := by
  let d (i j : Fin 3) (z : Point 2) := fderiv ℝ (fun y => V y j) z (Rotation.axis i)
  have hd (i j : Fin 3) : ContinuousOn (d i j) U :=
    ((hV j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  let w (z : Point 2) := d i j z - d j i z
  have hw : ContinuousOn w U := (hd i j).sub (hd j i)
  have hzero : ∀ᵐ z : Point 2, z ∈ U → w z = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hw.locallyIntegrableOn hU.measurableSet) fun g hg hgc hs => ?_
    have hg' : ContDiff ℝ 1 g := hg.of_le (by simp)
    let e (a : Fin 3) (z : Point 2) := fderiv ℝ g z (Rotation.axis a)
    have he (a : Fin 3) : Continuous (e a) :=
      (hg'.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hleft (a b : Fin 3) : Integrable (fun z => d a b z * g z) :=
      integrable_of_local_support hgc hs ((hd a b).mul hg.continuous.continuousOn)
        tsupport_mul_subset_right
    have hright (a b : Fin 3) : Integrable (fun z => V z b * e a z) :=
      integrable_of_local_support hgc hs ((hV b).continuousOn.mul (he a).continuousOn)
        (tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ _))
    have hparts (a b : Fin 3) :
        (∫ z, V z b * e a z) = -(∫ z, d a b z * g z) :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hleft a b) (hright a b)
        (integrable_of_local_support hgc hs ((hV b).continuousOn.mul hg.continuous.continuousOn)
          tsupport_mul_subset_right)
        (fun z hz => ((hV b).contDiffAt (hU.mem_nhds (hs hz))).differentiableAt one_ne_zero)
        (fun z _ => hg'.differentiable one_ne_zero z)
    have hz : (∫ z, (V z j * e i z - V z i * e j z)) = 0 := htest g hg hgc hs i j
    rw [integral_sub (hright i j) (hright j i), hparts i j, hparts j i, neg_sub_neg] at hz
    calc
      _ = ∫ z, (d i j z * g z - d j i z * g z) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change g z * (d i j z - d j i z) = d i j z * g z - d j i z * g z
        rw [mul_sub, mul_comm (g z) (d i j z), mul_comm (g z) (d j i z)]
      _ = 0 := by
        rw [integral_sub (hleft i j) (hleft j i), sub_eq_zero]
        exact (sub_eq_zero.mp hz).symm
  have hae : w =ᵐ[volume.restrict U] fun _ => 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr hzero
  have hp := Measure.eqOn_open_of_ae_eq hae hU hw continuousOn_const hx
  exact sub_eq_zero.mp hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
