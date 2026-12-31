module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Right
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! A fixed finite menu need only span the limiting low
coordinates. Pointwise convergence of its readings preserves
surjectivity with one bound on the resulting sections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

variable {U V E ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι}

variable [FiniteDimensional ℝ U]

theorem columns {P : ι → U →L[ℝ] V} {P₀ : U →L[ℝ] V}
    (ht : ∀ x, Tendsto (fun i => P i x) l (𝓝 (P₀ x))) : Tendsto P l (𝓝 P₀) := by
  let e := Module.finBasis ℝ U
  let M := fun j => StrongDual.smulRightL ℝ U V (e.coord j).toContinuousLinearMap
  have expand (A : U →L[ℝ] V) : (∑ j, M j (A (e j))) = A := by
    apply ContinuousLinearMap.ext
    intro x
    rw [_root_.sum_apply]
    change (∑ j, e.repr x j • A (e j)) = A x
    simp only [← map_smul,← map_sum,e.sum_repr]
  have h : Tendsto (fun i => ∑ j, M j (P i (e j))) l (𝓝 (∑ j, M j (P₀ (e j)))) :=
    tendsto_finsetSum _ fun j _ => ((M j).continuous.tendsto _).comp (ht _)
  simpa only [expand] using h

theorem section_bound {P : ι → V →L[ℝ] U} (S : U →L[ℝ] V)
    (ht : ∀ x, Tendsto (fun i => P i (S x)) l (𝓝 x)) :
    ∀ᶠ i in l, ∃ W : U →L[ℝ] V, ‖W‖ ≤ 2*‖S‖ ∧ ∀ x, P i (W x) = x := by
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have hc : Tendsto (fun i => (P i).comp S) l (𝓝 (1 : U →L[ℝ] U)) := columns ht
  have he := (tendsto_const_nhds (x := (1 : U →L[ℝ] U))).sub hc
  rw [sub_self] at he
  have hh := he.norm
  rw [norm_zero] at hh
  filter_upwards [hh.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with i hi
  obtain ⟨A,hA,ha⟩ := Reference.Boundary.correction (P i) S hi
  refine ⟨S.comp A,?_,hA⟩
  rw [mul_comm]
  exact (S.opNorm_comp_le A).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

theorem right {P₀ : V →L[ℝ] U} {P : ι → V →L[ℝ] U} (hp : Function.Surjective P₀)
    (ht : ∀ x, Tendsto (fun i => P i x) l (𝓝 (P₀ x))) :
    ∃ C > (0:ℝ), ∀ᶠ i in l, ∃ W : U →L[ℝ] V, ‖W‖ ≤ C ∧ ∀ x, P i (W x) = x := by
  obtain ⟨S,hS⟩ := P₀.exists_rightInverse_of_surjective (P₀.range_eq_top_of_surjective hp)
  have hu (x : U) : Tendsto (fun i => P i (S x)) l (𝓝 x) := by
    have he : P₀ (S x) = x := DFunLike.congr_fun hS x
    simpa only [he] using ht (S x)
  refine ⟨2*‖S‖+1,by positivity,?_⟩
  filter_upwards [section_bound S hu] with i hi
  obtain ⟨W,hW,hw⟩ := hi
  exact ⟨W,hW.trans (le_add_of_nonneg_right zero_le_one),hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
