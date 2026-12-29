module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Frame
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A compactly supported test pairs to zero with a current conserved
almost everywhere on its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

def current (V : Fin 3 → Point 2 → ℝ) (g : Point 2 → ℝ) (x : Point 2) : ℝ :=
  ∑ i, V i x * fderiv ℝ g x (Rotation.axis i)

def work (V : Fin 3 → Point 2 → ℝ) (g : Point 2 → ℝ) : ℝ := ∫ x, current V g x

theorem current_integrable (V : Fin 3 → Point 2 → ℝ) (g : Point 2 → ℝ)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hV : ∀ x ∈ tsupport g, ∀ i, ContinuousAt (V i) x) : Integrable (current V g) := by
  unfold current
  refine integrable_finsetSum _ fun i _ => ?_
  let d (x : Point 2) := fderiv ℝ g x (Rotation.axis i)
  have hd : Continuous d := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc' : HasCompactSupport (fun x => V i x * d x) := (hc.fderiv_apply ℝ _).mul_left
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun x => ?_) hc'
  by_cases hx : x ∈ tsupport g
  · exact (hV x hx i).mul hd.continuousAt
  have hnot : x ∉ tsupport d := fun h => hx (tsupport_fderiv_apply_subset ℝ _ h)
  refine (continuousAt_const : ContinuousAt (fun _ : Point 2 => (0:ℝ)) x).congr_of_eventuallyEq ?_
  refine (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun y hy => ?_
  change V i y * d y = 0
  have hy' : d y = 0 := hy
  rw [hy',mul_zero]

theorem work_zero (V : Fin 3 → Point 2 → ℝ) (g : Point 2 → ℝ)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hV : ∀ x ∈ tsupport g, ∀ i, ContDiffAt ℝ 1 (V i) x)
    (hz : ∀ᵐ x : Point 2, x ∈ tsupport g → (∑ i, fderiv ℝ (V i) x (Rotation.axis i)) = 0) :
    work V g = 0 := by
  let P (i : Fin 3) (x : Point 2) := V i x * g x
  have hsub (i : Fin 3) : tsupport (P i) ⊆ tsupport g := tsupport_mul_subset_right
  have hPc (i : Fin 3) : HasCompactSupport (P i) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (hsub i)
  have hP (i : Fin 3) : ContDiff ℝ 1 (P i) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport g
    · exact (hV x hx i).mul hg.contDiffAt
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hx (hsub i h)))
  have hd (i : Fin 3) : Integrable (fun x => fderiv ℝ (P i) x (Rotation.axis i)) :=
    (((hP i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hPc i).fderiv_apply ℝ _)
  have h₀ (i : Fin 3) : (∫ x, fderiv ℝ (P i) x (Rotation.axis i)) = 0 := by
    have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : Point 2 => (1:ℝ)) (g := P i) (v := Rotation.axis i)
      (by simp) (by simpa using hd i)
      (by simpa using (hP i).continuous.integrable_of_hasCompactSupport (hPc i))
      (fun _ _ => differentiableAt_const _) (fun _ _ => (hP i).differentiable one_ne_zero _)
    simpa using hi
  have he : ∀ᵐ x : Point 2, current V g x = ∑ i, fderiv ℝ (P i) x (Rotation.axis i) := by
    filter_upwards [hz] with x hx
    by_cases hmem : x ∈ tsupport g
    · have hprod (i : Fin 3) : fderiv ℝ (P i) x (Rotation.axis i) =
          V i x * fderiv ℝ g x (Rotation.axis i) + g x * fderiv ℝ (V i) x (Rotation.axis i) := by
        change fderiv ℝ (fun p => V i p * g p) x (Rotation.axis i) = _
        rw [fderiv_fun_mul ((hV x hmem i).differentiableAt one_ne_zero)
          (hg.differentiable one_ne_zero x)]
        simp only [add_apply, smul_apply, smul_eq_mul]
      simp only [current, hprod, Finset.sum_add_distrib, ← Finset.mul_sum, hx hmem, mul_zero, add_zero]
    · have hgd : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport ℝ hmem
      have hpd (i : Fin 3) : fderiv ℝ (P i) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h => hmem (hsub i h))
      simp only [current, hgd, hpd, zero_apply, mul_zero, Finset.sum_const_zero]
  rw [work, integral_congr_ae he, integral_finsetSum _ fun i _ => hd i]
  exact Finset.sum_eq_zero fun i _ => h₀ i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
