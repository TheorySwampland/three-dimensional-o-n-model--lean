module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Product

/-!
# Finite scalar combinations of shell limits
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {k : ℕ} {ι : Type} [Fintype ι]

theorem shell_weighted {F : ℝ → Config 2 k → ℝ} {f w : Config 2 k → ℝ}
    (hw : Continuous w) (hf : TendstoUniformlyOn F f (𝓝[>] (0:ℝ)) (shell k)) :
    TendstoUniformlyOn (fun t u => w u * F t u) (fun u => w u * f u)
      (𝓝[>] (0:ℝ)) (shell k) := by
  obtain ⟨M,hM⟩ := (compact_shell k).exists_bound_of_continuousOn hw.continuousOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun d hd => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (d / (|M|+1)) (by positivity)] with t ht
  intro u hu
  specialize ht u hu
  rw [dist_eq_norm] at ht
  rw [dist_eq_norm,← mul_sub,norm_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((hM u hu).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    (norm_nonneg _)) ?_
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp ht

theorem shell_sum {F : ι → ℝ → Config 2 k → ℝ} {f w : ι → Config 2 k → ℝ}
    (hw : ∀ i, Continuous (w i))
    (hf : ∀ i, TendstoUniformlyOn (F i) (f i) (𝓝[>] (0:ℝ)) (shell k)) :
    TendstoUniformlyOn (fun t u => ∑ i, w i u * F i t u)
      (fun u => ∑ i, w i u * f i u) (𝓝[>] (0:ℝ)) (shell k) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    refine Metric.tendstoUniformlyOn_iff.mpr fun d hd => ?_
    simp only [Finset.sum_empty,dist_self]
    exact Eventually.of_forall fun _ _ _ => hd
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (shell_weighted (hw i) (hf i)).add ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
