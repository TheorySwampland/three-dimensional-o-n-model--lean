module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Hole.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The two norms of a reading are comparable up to a small part of the
norm on a larger box. Deleting a small distant box changes the law of a
far wall only a little, and the large values of a prediction are paid by
the first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Stress Stress.Fixed Stress.Fixed.Construction Detect
open Stress.Fixed.Construction.WallGate (Angle.uniformCross_swap)
open Detect (gibbsAverage freeCube prediction)
open Detect.Displacement.Posterior (Costs)
open StatisticalMechanics.LayerBridge

variable {β : ℝ} {S r s : ℕ} {l : Observable → ℝ} {N M n δ : ℝ} {X Y : Observable}

private theorem far_wall {n : ℕ} (hn : 0 < n) {x : Site} (hx : x ∈ cubeWall n) :
    (n:ℝ) ≤ ‖x - 0‖ := by
  rw [sub_zero]
  by_contra h
  have h' := (Finset.mem_sdiff.mp hx).2
  refine h' (Critical.mem_box_norm.mpr ?_)
  have hi : ‖x‖ < (n:ℝ) := not_le.mp h
  rw [Pi.norm_def] at hi ⊢
  have hj : (Finset.univ.sup fun b => ‖x b‖₊) < (n : NNReal) := by exact_mod_cast hi
  have hk : (Finset.univ.sup fun b => ‖x b‖₊) ≤ ((n-1 : ℕ) : NNReal) := by
    refine Finset.sup_le fun b _ => ?_
    have hb := (Finset.le_sup (f := fun b => ‖x b‖₊) (Finset.mem_univ b)).trans_lt hj
    have hc : ‖x b‖ < (n:ℝ) := by exact_mod_cast hb
    rw [Int.norm_eq_abs] at hc
    have hd : |x b| < (n:ℤ) := by exact_mod_cast hc
    have he : |x b| ≤ ((n-1:ℕ):ℤ) := by omega
    have hf : ‖x b‖ ≤ ((n-1:ℕ):ℝ) := by rw [Int.norm_eq_abs]; exact_mod_cast he
    exact_mod_cast hf
  exact_mod_cast hk

/-- Deleting a small box in the middle changes tests on the wall little. -/
theorem outside_small (hδ : 0 < δ) : ∃ K : ℕ, 16 ≤ K ∧ ∀ β : ℝ, Coupling β → ∀ r : ℕ, 1 ≤ r →
    ∀ H : Observable, Continuous H → DependsOn H (cubeWall (K*r) : Set Site) →
      (∀ σ, H σ ∈ Set.Icc 0 1) →
      (∫ σ, H σ ∂(Detect.outside β r (K*r)).toMeasure) ≤
        (∫ σ, H σ ∂(freeCube β (K*r)).toMeasure) + δ := by
  let η := min (1/4) (Real.sqrt (δ/8))
  have hη : 0 < η := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨m,hm,hc⟩ := WallGate.Thin.smallCross Current.bounded_twist η hη
  refine ⟨16*m,by omega,?_⟩
  intro β hβ r hr H hH hs hb
  let R := 16*m*r
  have hR : 0 < R := by positivity
  have hr' : 5*r ≤ R := by unfold R; nlinarith
  let C := η * Real.sqrt (((4*r+1:ℕ):ℝ)/R)
  have hq : Real.sqrt (((4*r+1:ℕ):ℝ)/R) ≤ 1 := by
    refine Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr ?_)
    exact_mod_cast (by omega : 4*r+1 ≤ R)
  have hC₀ : 0 ≤ C := by positivity
  have hC : C ≤ η := mul_le_of_le_one_right hη.le hq
  have hcross : WallGate.Angle.UniformCross (box (4*R)) (cubeWall R) (box (4*r+1)) C := by
    refine WallGate.Angle.uniformCross_swap (hc (4*r+1) R (by omega) ?_ 0 _ _ _ ?_
      fun x hx => far_wall hR hx)
    · unfold R; nlinarith
    intro x hx
    rw [sub_zero]
    exact Critical.mem_box_norm.mp hx
  have hd : Disjoint (cubeWall R) (box (4*r+1)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h₁ := far_wall hR hx
    rw [sub_zero] at h₁
    have h₂ := h₁.trans (Critical.mem_box_norm.mp hy)
    have h₃ : R ≤ 4*r+1 := by exact_mod_cast h₂
    unfold R at h₃
    nlinarith
  have hsub : cubeWall R ⊆ box (4*R) := Finset.sdiff_subset.trans (Cut.box_subset (by omega))
  have hf : Continuous fun σ => 1 - H σ := continuous_const.sub hH
  have ht := Hole.kept_comparison (β := β) ⟨0,Critical.mem_box_norm.mpr (by simp)⟩ hsub hd hcross
    (hC.trans (min_le_left _ _)) hf (fun σ => sub_nonneg.mpr (hb σ).2)
    fun σ τ h => congrArg (1 - ·) (hs h)
  have hi (μ : ProbabilityMeasure (SpinConfiguration 2)) : Integrable H μ.toMeasure :=
    (IsBoundedObservable.of_continuous hH).integrable μ
  have hsq : 8*C^2 ≤ δ := by
    have hh : C ≤ Real.sqrt (δ/8) := hC.trans (min_le_right _ _)
    have hh' := pow_le_pow_left₀ hC₀ hh 2
    rw [Real.sq_sqrt (by positivity)] at hh'
    linarith only [hh']
  rw [integral_sub (integrable_const _) (hi _),integral_sub (integrable_const _) (hi _)] at ht
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at ht
  change 1 - (∫ σ, H σ ∂(freeCube β R).toMeasure) ≤
    (1+8*C^2)*(1 - ∫ σ, H σ ∂(Detect.outside β r R).toMeasure) at ht
  change (∫ σ, H σ ∂(Detect.outside β r R).toMeasure) ≤
    (∫ σ, H σ ∂(freeCube β R).toMeasure) + δ
  have hx : 0 ≤ ∫ σ, H σ ∂(Detect.outside β r R).toMeasure :=
    integral_nonneg fun σ => (hb σ).1
  nlinarith only [ht,hsq,mul_nonneg (by positivity : 0 ≤ 8*C^2) hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
