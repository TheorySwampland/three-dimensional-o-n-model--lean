module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Section
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Continuous Gram readings give continuous norms of finite probe
combinations, and local approximation transfers this continuity to a section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Filter Set
open scoped InnerProductSpace Topology

variable {X ι : Type*} [TopologicalSpace X]
  {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  {V : ∀ x, ι → H x} {U : ∀ x, H x}

private theorem continuous_inner_combination
    (h : ∀ i, Continuous (fun x => ⟪U x,V x i⟫_ℂ)) (a : ι →₀ ℂ) :
    Continuous (fun x => ⟪U x, Finsupp.linearCombination ℂ (V x) a⟫_ℂ) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, inner_smul_right]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (h i)

private theorem continuous_combination_norm_sq
    (hV : ∀ i j, Continuous (fun x => ⟪V x i,V x j⟫_ℂ)) (a : ι →₀ ℂ) :
    Continuous (fun x => ‖Finsupp.linearCombination ℂ (V x) a‖^2) := by
  let L (x : X) := Finsupp.linearCombination ℂ (V x) a
  have hL (j : ι) : Continuous (fun x => ⟪L x,V x j⟫_ℂ) := by
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hV i j)
  have he : (fun x => ‖L x‖^2) = Complex.re ∘ (fun x => ⟪L x,L x⟫_ℂ) :=
    funext fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (L x)).symm
  change Continuous (fun x => ‖L x‖^2)
  rw [he]
  exact Complex.continuous_re.comp (continuous_inner_combination hL a)

namespace Approximable

theorem of_continuous
    (hV : ∀ i j, Continuous (fun x => ⟪V x i,V x j⟫_ℂ))
    (hspan : ∀ x, U x ∈ (Submodule.span ℂ (range (V x))).topologicalClosure)
    (hU : ∀ i, Continuous (fun x => ⟪U x,V x i⟫_ℂ))
    (hn : Continuous (fun x => ‖U x‖^2)) : Approximable V U := by
  intro x ε hε
  have hx := hspan x
  rw [← Finsupp.range_linearCombination ℂ (v := V x)] at hx
  change U x ∈ closure (range (Finsupp.linearCombination ℂ (V x))) at hx
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp hx ε hε
  let L (y : X) := Finsupp.linearCombination ℂ (V y) a
  have hp : Continuous (fun y => ‖U y-L y‖^2) := by
    have he : (fun y => ‖U y-L y‖^2) =
        fun y => ‖U y‖^2 - 2*(⟪U y,L y⟫_ℂ).re + ‖L y‖^2 :=
      funext fun y => norm_sub_sq (𝕜 := ℂ) (U y) (L y)
    rw [he]
    exact (hn.sub (continuous_const.mul
      (Complex.continuous_re.comp (continuous_inner_combination hU a)))).add
      (continuous_combination_norm_sq hV a)
  have hl : Continuous (fun y => ‖U y-L y‖) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.comp hp
  have ha' : ‖U x-L x‖ < ε := by simpa only [dist_eq_norm] using ha
  exact ⟨a,(hl.continuousAt.eventually_lt_const ha').mono fun _ h => h.le⟩

theorem continuous_norm (hU : Approximable V U)
    (hV : ∀ i j, Continuous (fun x => ⟪V x i,V x j⟫_ℂ)) :
    Continuous (fun x => ‖U x‖) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,ha⟩ := hU x (ε/4) (by linarith only [hε])
  let L (y : X) := ‖Finsupp.linearCombination ℂ (V y) a‖
  have hL : Continuous L := by
    simpa only [L, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.comp (continuous_combination_norm_sq hV a)
  have hnear := Metric.tendsto_nhds.mp (hL.continuousAt (x := x)) (ε/2) (half_pos hε)
  have hx : dist (L x) ‖U x‖ ≤ ε/4 := by
    rw [dist_comm, Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans ha.self_of_nhds
  filter_upwards [ha,hnear] with y hy hxy
  have hz : dist ‖U y‖ (L y) ≤ ε/4 := by
    rw [Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans hy
  exact (dist_triangle4 ‖U y‖ (L y) (L x) ‖U x‖).trans_lt (by linarith only [hz,hxy,hx])

theorem continuous_norm_sq (hU : Approximable V U)
    (hV : ∀ i j, Continuous (fun x => ⟪V x i,V x j⟫_ℂ)) :
    Continuous (fun x => ‖U x‖^2) :=
  (hU.continuous_norm hV).pow 2

end Approximable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
