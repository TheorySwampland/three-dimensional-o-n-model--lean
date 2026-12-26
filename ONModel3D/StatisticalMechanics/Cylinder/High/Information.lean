module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Exchange
public import ONModel3D.StatisticalMechanics.Cylinder.High.Chain
import Mathlib.Tactic

/-! Two-layer information on a finite graph is bounded by the transverse kernel at neighboring sites. -/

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

open LayerBridge.Capacity (mean_sub mean_add mean_const_mul mean_mono)

def score (J : V → V → ℝ) (H : V → SpinSpace N) (U : Finset V) :=
  mean (spins J H) (outer J H U)

def information (J : V → V → ℝ) (H : V → SpinSpace N) (A B : Finset V) :=
  score J H (A ∪ B) + score J H ∅ - (score J H A + score J H B)

theorem score_diff (J : V → V → ℝ) (H : V → SpinSpace N) (A B C D : Finset V) :
    score J H A + score J H B - (score J H C + score J H D) =
      mean (spins J H) (fun σ => outer J H A σ + outer J H B σ -
        (outer J H C σ + outer J H D σ)) := by
  have ho := continuous_outer J H
  have hu := continuous_spins J H
  rw [mean_sub _ ((ho A).fun_add (ho B)) ((ho C).fun_add (ho D)) hu,
    mean_add _ (ho A) (ho B) hu, mean_add _ (ho C) (ho D) hu]
  rfl

theorem information_bound (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hD : ∀ x, ∑ z, J z x ≤ D) (hM : 0 ≤ M) (hd : Disjoint A B)
    (hn : ∀ x ∈ A, ∀ y ∈ B, J x y = 0)
    (hs : ∀ x ∈ A, ∀ y ∈ B, ∀ i, J i x = 0 ∨ J i y = 0)
    (hf : ∀ x ∈ A, ∀ y ∈ B, ∀ i j, J i x ≠ 0 → J j y ≠ 0 → Predict.openKernel J H i j ≤ M) :
    information J H A B ≤ A.card * (B.card * (penalty D * M)) := by
  refine chain _ _ hd fun x hx y hy S hx' hy' => ?_
  let U := S ∪ {x} ∪ {y}
  have hxy := Finset.disjoint_left.mp hd hx
  have hne : y ≠ x := fun he => hxy (he ▸ hy)
  have hc : ∀ σ, outer J H U σ + outer J H S σ -
      (outer J H (S ∪ {x}) σ + outer J H (S ∪ {y}) σ) ≤
      cost J U {x} {y} * bridge J H U {x} {y} σ :=
    increment_bound hJ hJ0 rfl (by simpa) (by simpa) (by simpa)
      (by simpa using hn x hx y hy) (fun i _ => by simpa using hs x hx y hy i)
  have ho := continuous_outer J H
  rw [score_diff]
  refine (mean_mono (continuous_spins J H) (((ho U).fun_add (ho S)).fun_sub
    ((ho _).fun_add (ho _))) (continuous_const.fun_mul (Markov.continuous_bridge hJ0 H U {x} {y}))
    hc).trans ?_
  rw [mean_const_mul]
  exact bridge_bound hJ hJ0 hD hM (hf x hx y hy) U

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
