module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Truncate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An arbitrary local matrix on the vacuum can be tested against a
distant diagonal reading using only the retained classical register. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open Filter MeasureTheory Finset Matrix
open UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer
open Wave (full restrictBits)
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {α : Type} [DecidableEq α] {F W D : Finset α}
    (μ : ProbabilityMeasure (α → Bool))

open Scaling.Equator.Prior.Square (shannon)
open Wave (onRegion)
open Hole.Entropy (conditional)

theorem finite (hF : F ⊆ W) (hW : W ⊆ D)
    {δ C : ℝ} (hδ : 0 < δ)
    (hi : cmi (shannon μ) F (W \ F) (D \ W) ≤ (δ^2/2)^2)
    (T : Matrix (Pattern F) (Pattern F) ℂ)
    (hT : ‖onRegion (hF.trans hW) T‖ ≤ C) (f g : Pattern D → ℝ)
    (hf : ∀ p, |f p| ≤ 1) (hg : ∀ p, |g p| ≤ 1)
    (he : ∀ t : Pattern W → ℂ, (∀ w, ‖t w‖ ≤ 1) →
      ‖∑ p : Pattern D, weight μ p • (t (restrictBits hW p) * ((f p-g p : ℝ) : ℂ))‖ ≤ δ^2) :
    let v := onRegion (hF.trans hW) T (full μ D)
    ‖inner ℂ v (Hole.Project.read μ D f) - inner ℂ v (Hole.Project.read μ D g)‖ ≤
      (4*C + 2*C^2 + 1)*δ := by
  let k (z : Pattern (W \ F)) (x : Pattern (D \ W)) := conditional μ z x
  let L := onRegion (hF.trans hW) T
  let u := retainedLift hW k (full μ W)
  let v := full μ D
  let a := onRegion hF T (full μ W)
  let b := fun p => f p-g p
  let Y := Hole.Project.read μ D b
  let X := test μ hW a b
  have hC : 0 ≤ C := (norm_nonneg _).trans hT
  have ha : ‖a‖ ≤ C := by
    refine ((onRegion hF T).le_opNorm _).trans ?_
    rw [Wave.norm_full,mul_one,Edge.norm_onRegion,← Edge.norm_onRegion (hF.trans hW)]
    exact hT
  have hd : ‖v-u‖ ≤ δ := by
    have h := lift_error μ μ hF hW (η := 0) (by simp) hi
    rw [Real.sqrt_zero,zero_add,Real.sqrt_sq (by positivity),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.sqrt_sq hδ.le] at h
    exact h
  have hb (p) : |b p| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hf p) (hg p)).trans_eq one_add_one_eq_two)
  have hy : ‖Y‖ ≤ 2 := by
    change ‖Hole.Project.read μ D (fun p => f p-g p)‖ ≤ 2
    rw [← Hole.Project.read_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (Hole.Project.norm_read_le_one μ D hf)
      (Hole.Project.norm_read_le_one μ D hg)).trans_eq one_add_one_eq_two)
  have hx : ‖X‖ ≤ 2*C := (test_norm μ hW a hb).trans (mul_le_mul_of_nonneg_left ha zero_le_two)
  have heq : inner ℂ (L u) Y = inner ℂ u X := by
    dsimp only [L,u]
    rw [retainedLift_action hF hW k]
    exact lift_pair μ hW k a b
  have h₁ : ‖inner ℂ (L v) Y - inner ℂ (L u) Y‖ ≤ C*δ*2 := by
    rw [← inner_sub_left,← map_sub]
    have hl : ‖L (v-u)‖ ≤ C*δ :=
      (L.le_opNorm _).trans (mul_le_mul hT hd (norm_nonneg _) hC)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hl hy (norm_nonneg _) (by positivity))
  have h₂ : ‖inner ℂ u X - inner ℂ v X‖ ≤ δ*(2*C) := by
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul ((norm_sub_rev _ _).trans_le hd) hx (norm_nonneg _) hδ.le)
  have h₃ : ‖inner ℂ v X‖ ≤ δ + 2*δ*C^2 :=
    (test_bound μ hW a hb hδ he).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2)
        (by positivity)))
  rw [heq] at h₁
  dsimp only
  rw [← inner_sub_right,Hole.Project.read_sub]
  change ‖inner ℂ (L v) Y‖ ≤ _
  have h₄ := (norm_sub_le_norm_sub_add_norm_sub (inner ℂ (L v) Y) (inner ℂ u X)
    (inner ℂ v X)).trans (add_le_add h₁ h₂)
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (inner ℂ (L v) Y) (inner ℂ v X) 0
  rw [sub_zero,sub_zero] at h₅
  linarith only [h₃,h₄,h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
end
