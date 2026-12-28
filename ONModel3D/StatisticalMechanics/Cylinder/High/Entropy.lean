module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Information
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Curvature
import Mathlib.Tactic

/-! A variational bound using the two unnormalized square roots of the marginal densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open LeeYang (mean prior partition)
open Stiffness
open Stiffness.Markov (outer spins moment continuous_outer continuous_spins bridge cost load off rest vectors)
open LayerBridge.Capacity (splice)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {S A B U : Finset V} {x y : V} {D M : ℝ}

open FixedCenter.Large.Plane (exp_mean_le)
open LayerBridge.Capacity (mean_sub mean_add mean_const_mul mean_const)

variable {u : (V → Spin N) → ℝ}

theorem score_test (hJ : ∀ x y, J x y = J y x) (hu : Continuous u)
    (hp : ∀ σ, 0 < u σ)
    (hd : ∀ η σ, u (splice U η σ) = u σ)
    (hm : (∫ σ, u σ ^ 2 ∂prior V N) = partition (spins J H)) :
    2 * mean (spins J H) (fun σ => Real.log (u σ)) ≤ score J H U := by
  let F (σ : V → Spin N) := 2 * Real.log (u σ) - outer J H U σ
  have hl := hu.log fun σ => (hp σ).ne'
  have hc : Continuous F := (continuous_const.mul hl).sub (continuous_outer _ _ _)
  have he : mean (spins J H) (fun σ => Real.exp (F σ)) = 1 := by
    rw [LeeYang.mean, outer_test hJ U hc.rexp (fun η σ => ?_)]
    · have hF (σ) : Real.exp (F σ) * Real.exp (outer J H U σ) = u σ ^ 2 := by
        dsimp only [F]
        rw [← Real.exp_add, sub_add_cancel, two_mul, Real.exp_add, Real.exp_log (hp σ), sq]
      simp only [hF]
      rw [hm, div_self (LeeYang.partition_pos (continuous_spins J H)).ne']
    · dsimp only [F]
      rw [hd]
      exact congrArg (fun x => Real.exp (2 * Real.log (u σ) - x))
        (outer_congr hJ (fun x hx => by simp [splice, hx]))
  have hb := (exp_mean_le (continuous_spins J H) hc).trans_eq he
  dsimp only [F] at hb
  rw [Real.exp_le_one_iff, mean_sub _ (continuous_const.fun_mul hl)
    (continuous_outer J H U) (continuous_spins J H), mean_const_mul] at hb
  exact sub_nonpos.mp hb

def root (J : V → V → ℝ) (H : V → SpinSpace N) (A : Finset V) (σ : V → Spin N) :=
  Real.exp ((1/2:ℝ) * outer J H A σ)

theorem continuous_root (J : V → V → ℝ) (H : V → SpinSpace N) (A : Finset V) :
    Continuous (root J H A) :=
  (continuous_const.mul (continuous_outer J H A)).rexp

theorem root_square (J : V → V → ℝ) (H : V → SpinSpace N) (A : Finset V)
    (σ : V → Spin N) :
    root J H A σ ^ 2 = Real.exp (outer J H A σ) := by
  rw [root, sq, ← Real.exp_add]
  congr 1
  ring

theorem score_empty (hJ : ∀ x y, J x y = J y x) (H : V → SpinSpace N) :
    score J H ∅ = Real.log (partition (spins J H)) := by
  rw [score, show outer J H ∅ = fun _ => Real.log (partition (spins J H)) by
    funext σ; exact outer_empty hJ σ]
  exact mean_const (continuous_spins J H) _

theorem affinity (hJ : ∀ x y, J x y = J y x) (hu : Continuous u) (hp : ∀ σ, 0 < u σ)
    (hd : ∀ η σ, u (splice (A ∪ B) η σ) = u σ)
    (hm : (∫ σ, u σ ^ 2 ∂prior V N) = partition (spins J H)) :
    Real.exp ((Real.log (partition (spins J H)) - information J H A B)/2) ≤
      mean (spins J H) (fun σ => root J H A σ * root J H B σ / u σ) := by
  let F (σ : V → Spin N) := (1/2:ℝ) * (outer J H A σ + outer J H B σ) - Real.log (u σ)
  have hl := hu.log fun σ => (hp σ).ne'
  have ho := continuous_outer J H
  have hc : Continuous F := (continuous_const.mul ((ho A).add (ho B))).sub hl
  have he (σ) : Real.exp (F σ) = root J H A σ * root J H B σ / u σ := by
    dsimp only [F]
    rw [mul_add, Real.exp_sub, Real.exp_add, Real.exp_log (hp σ)]
    rfl
  have hb := exp_mean_le (continuous_spins J H) hc
  simp only [he] at hb
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  have hs := score_test hJ hu hp hd hm
  dsimp only [F]
  rw [information, score_empty hJ, mean_sub _ (continuous_const.fun_mul
    ((ho A).fun_add (ho B))) hl (continuous_spins J H), mean_const_mul,
    mean_add _ (ho A) (ho B) (continuous_spins J H)]
  unfold score at *
  linarith only [hs]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
