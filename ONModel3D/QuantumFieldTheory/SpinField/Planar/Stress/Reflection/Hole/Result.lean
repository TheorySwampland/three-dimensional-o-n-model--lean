module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Graph
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The small-hole estimate

A comparison of positive tests on the distant wall gives a one-sided
additive estimate by testing the complementary function. The defect
is of order `1 / b` uniformly in the inner radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

open Angle Real

variable {R t b : ℕ} {C : ℝ}

theorem comparison (hr : 4 * t + 1 < R)
    (hc : UniformCross (box (4 * R)) (box (4 * t + 1)) (cubeWall R) C)
    (hC : C ≤ 1 / 4)
    {H : Observable} (hh : IsBoundedObservable H) (hs : DependsOn H (cubeWall R : Set Site)) :
    (∫ σ, |H σ| ∂(freeCube R).toMeasure) ≤
      (1 + 8 * C ^ 2) * ∫ σ, |H σ| ∂(outside t R).toMeasure := by
  have hl : cubeWall R ⊆ box (4 * R) := Finset.sdiff_subset.trans (box_le_box (by omega))
  have hd : Disjoint (cubeWall R) (box (4 * t + 1)) :=
    Finset.disjoint_left.mpr (fun x hx => wall_disjoint_of_lt hr x hx)
  have he := bounded_comparison (freeCube R) (fun _ : Unit => outside t R)
    (fun _ => (cubeWall R : Set Site)) (C := 1 + 8 * C ^ 2)
  simp only [Fintype.prod_unique] at he
  exact he (fun F hf hp hs => kept_comparison ⟨0, origin_mem _⟩ hl hd
    (uniformCross_swap hc) hC (hf _) (hp _) (hs _)) (fun _ => H) (fun _ => hh) (fun _ => hs)

private theorem complement {H : Observable} (hh : IsBoundedObservable H) (hu : ∀ σ, H σ ≤ 1)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    (∫ σ, |1 - H σ| ∂μ.toMeasure) = 1 - ∫ σ, H σ ∂μ.toMeasure := by
  simp only [abs_of_nonneg (sub_nonneg.mpr (hu _))]
  rw [integral_sub (integrable_const _) (hh.integrable _), integral_const, probReal_univ, one_smul]

theorem hole_of_cross (hr : 4 * t + 1 < R)
    (hc : UniformCross (box (4 * R)) (box (4 * t + 1)) (cubeWall R) C)
    (hC : C ≤ 1 / 4) : HoleBound t R (8 * C ^ 2) := by
  intro H hm hs hp hu
  have hh : IsBoundedObservable H :=
    ⟨hm, 1, fun σ => (abs_of_nonneg (hp σ)).le.trans (hu σ)⟩
  have ht : IsBoundedObservable (fun _ => (1 : ℝ)) := .of_continuous continuous_const
  have he := comparison hr hc hC (ht.sub hh) (fun _ _ h => congrArg (1 - ·) (hs h))
  simp only [Pi.sub_apply, complement hh hu] at he
  have h₁ : 0 ≤ ∫ σ, H σ ∂(outside t R).toMeasure := integral_nonneg hp
  linarith only [he, mul_nonneg (sq_nonneg C) h₁]

theorem JointBound.smallHole (h : JointBound C) (hC : 0 < C) : SmallHole := by
  let D := ((((2 * 200 + 1 : ℕ) ^ 3 : ℕ) : ℝ) * 4 * (2 * C))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨8 * D ^ 2, by positivity, ?_⟩
  have hs : Tendsto (fun b : ℕ => √(b : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1000,
    (hs.const_div_atTop (2 * C)).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    (hs.const_div_atTop D).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with b hb hu hd
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hr : 4 * t + 1 < b * t := by
    have h₁ := Nat.mul_le_mul_right t hb
    omega
  have he := hole_of_cross hr (h.uniform hC ht hb hu) hd
  change HoleBound t (b * t) (8 * (D / √(b : ℝ)) ^ 2) at he
  rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg b), ← mul_div_assoc] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
