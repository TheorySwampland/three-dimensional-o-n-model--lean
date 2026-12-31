module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Ward

/-! Integrate the dilation identity on the positive ray, parametrized by logarithmic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open UniqueCFT (sqLength specialMap specialDenom)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) (v : Fin m → Symbol) (d : ℝ)

open Real (exp)

theorem acts_scale (hD : ScaleWard A v d) {r : ℝ} (hr : 0 < r) :
    Acts A d (r • ·) (fun _ => r) v := by
  intro z hz _
  let y := fun s : ℝ => exp s • z
  let F := fun s => A.H m v (y s)
  let W := fun s : ℝ => ∏ i, exp s ^ dimension d (v i)
  have hF (s) : HasDerivAt F (fderiv ℝ (A.H m v) (y s) (y s)) s := by
    have hi : Function.Injective (y s) :=
      (smul_right_injective (Point 2) (Real.exp_pos s).ne').comp hz
    have hy : HasDerivAt y (y s) s := (Real.hasDerivAt_exp s).smul_const z
    exact ((A.read v).analytic hi).differentiableAt.hasFDerivAt.comp_hasDerivAt s hy
  have hW (s) : HasDerivAt W ((∑ i, dimension d (v i)) * W s) s := by
    refine UniqueCFT.hasDerivAt_prod_of_relative Finset.univ
      (fun i s => exp s ^ dimension d (v i)) (fun i => dimension d (v i)) s ?_
    intro i _
    refine ((Real.hasDerivAt_exp s).rpow_const (p := dimension d (v i))
      (Or.inl (Real.exp_pos s).ne')).congr_deriv ?_
    rw [Real.rpow_sub_one (Real.exp_pos s).ne']
    field_simp
  have hc := weighted_constant hF (b := fun _ => ∑ i, dimension d (v i)) hW
    (fun s => hD (z := y s) ((smul_right_injective (Point 2) (Real.exp_pos s).ne').comp hz))
    (Real.log r)
  simpa only [F,W,y,Real.exp_zero,one_smul,Real.one_rpow,Finset.prod_const_one,
    Real.exp_log hr,one_mul] using! hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
