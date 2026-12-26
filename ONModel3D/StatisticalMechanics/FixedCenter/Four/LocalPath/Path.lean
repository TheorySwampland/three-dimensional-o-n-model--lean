module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath.Drift

/-! A common noise sample leaves all unaffected trajectories unchanged. On the incident branches, a drift displacement of 16 costs at most 16 times the horizon, uniformly over the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Index)
open Leaf (Side corner)
open Five.Angular (Flow)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ θ : ℝ}

theorem short (hc : 1 ≤ C) (hb : 0 ≤ b) (hs : b*C^8 ≤ 1/256) :
    b*C + 2*(C*√b) ≤ 1/2 := by
  have h₁ : b*C ≤ 1/256 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hc (by decide : 8 ≠ 0)) hb).trans hs
  have h₂ : C * √b ≤ 1/16 := by
    rw [← sq_le_sq₀ (by positivity : 0 ≤ C * √b) (by norm_num : (0:ℝ) ≤ 1/16),
      mul_pow, Real.sq_sqrt hb, mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by decide : 2 ≤ 8)) hb).trans
      (hs.trans (by norm_num))
  linarith only [h₁,h₂]

theorem time_le (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (k : Fin m) :
    Polar.time Δ k ≤ b := by
  refine (mul_le_mul_of_nonneg_right ?_ hΔ.le).trans hm
  exact_mod_cast k.isLt

theorem safe (G : Graph N V E) (x : World N V E m) (i : Side E)
    (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hC : 1 ≤ C) (hs : b*C^8 ≤ 1/256)
    (hq : Fill.InBall C x.1.2 i.1)
    (hw : ∀ l, Mesh.maximum x.2 ((i,true),l) ≤ C * √b) :
    ∀ k : Fin m, ‖(G.path Δ x).2 (i,true) k‖ ∈ Set.Icc (1/2:ℝ) 2 :=
  Likelihood.safe_of_maximum G x.1 x.2 i hΔ hm
    (short hC ((mul_nonneg (Nat.cast_nonneg _) hΔ.le).trans hm) hs)
    (center_le (q := x.1) hC hq true) hw

theorem path_diff (G : Graph N V E) (x y : World N V E m) (i : Side E)
    (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hw : x.2 = y.2)
    (hd : ‖G.drift x.1 (i,true) - G.drift y.1 (i,true)‖ ≤ 16) (k : Fin m) :
    |‖(G.path Δ x).2 (i,true) k‖ - ‖(G.path Δ y).2 (i,true) k‖| ≤ 16*b := by
  have ht := Convert.time_pos hΔ k
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simp only [Stream.Graph.path, Stream.Graph.Z, hw, add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub, ← mul_sub]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm]
  exact mul_le_mul hd (time_le hΔ hm k) ht.le (by norm_num)

variable [DecidableEq V] [DecidableEq E] (G : Graph N V E)
  {q : Base N V E} {j : Spot.Site V E} {i : Side E}

theorem path_sub (h : Spot.Allow C δ) (x : World N V E m) (neg : Bool) (i : Side E)
    (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b)
    (hl : Spot.level G C j (Rotation.turn G θ x.1) ≤ Spot.size C) (hq : Fill.InBall C x.1.2 i.1)
    (k : Fin m) :
    |‖(G.path Δ x).2 (i,true) k‖ -
      ‖(G.path Δ (Spot.revise G C δ θ neg j x)).2 (i,true) k‖| ≤ 16*b :=
  path_diff G x (Spot.revise G C δ θ neg j x) i hΔ hm rfl (drift_sub G h hl neg i hq) k

theorem path_off [Fintype E] (C δ θ Δ : ℝ) (neg : Bool) (x : World N V E m)
    (hi : i ∉ Spot.ends G j) (k : Fin m) :
    ‖(G.path Δ x).2 (i,true) k‖ = ‖(G.path Δ (Spot.revise G C δ θ neg j x)).2 (i,true) k‖ := by
  simp only [Stream.Graph.path, Stream.Graph.Z, drift_off G C δ θ neg x.1 hi]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath
end
