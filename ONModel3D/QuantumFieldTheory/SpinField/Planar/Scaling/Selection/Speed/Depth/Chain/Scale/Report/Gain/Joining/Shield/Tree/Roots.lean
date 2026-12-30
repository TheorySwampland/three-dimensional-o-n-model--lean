module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Census
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the coarse path once and each root tree
independently. Merging the pools without overlap preserves the
uniform bound on eligible second marks per leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status Witness exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

open Sweep (Limited cost cost_nonneg cost_list Census)

variable [Fintype T] {L : List E} {M D ρ α : ℝ} {h : ℕ}

def roots (G : Grid E) (B : Balls T E) (m n : ℕ) (z : E) (R r : ℝ) (h : ℕ) :=
  (paths G z R r h).biUnion (forest G B m n r)

def expense (G : Grid E) (R r α : ℝ) (h : ℕ) :=
  G.constant*(1+R/r)^3*α*(steps G*α)^h

theorem forest_limited (hd : Density B m M D) (hD : 0 ≤ D) (hr : 0 < r)
    (hs : Spaced r L) : Limited (forest G B m n r L) D := by
  induction L with
  | nil =>
    intro w hw
    rw [forest,mem_singleton] at hw
    simp [hw,Witness.tips]
  | cons z l ih =>
    intro w hw
    rw [forest] at hw
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_join.mp hw
    exact merge_limited (forest_disjoint hs hr hu hv).1
      (limited hd hD hr _ hu) (ih (List.pairwise_cons.mp hs).2 _ hv)

theorem forest_bound (hd : Density B m M D) (hρ : 0 ≤ ρ) (hα : 0 ≤ α)
    (he : (M+1)*ρ + arity G * α^2 ≤ α) (hr : 0 < r)
    (hs : Spaced r L) : cost (forest G B m n r L) ρ ≤ α^L.length := by
  induction L with
  | nil => simp [forest,cost,Witness.tips]
  | cons z l ih =>
    rw [forest,List.length_cons,pow_succ']
    exact (cost_join hρ (fun _ hu _ hv => (forest_disjoint hs hr hu hv).1)).trans
      (mul_le_mul (cost_bound hd hρ hα he hr) (ih (List.pairwise_cons.mp hs).2)
        (cost_nonneg hρ _) hα)

theorem root_bound (hd : Density B m M D) (hρ : 0 ≤ ρ) (hα : 0 ≤ α)
    (he : (M+1)*ρ + arity G * α^2 ≤ α) (hr : 0 < r) (hR : 0 ≤ R) :
    cost (roots G B m n z R r h) ρ ≤ expense G R r α h := by
  refine (cost_list hρ _ _).trans ?_
  calc
    _ ≤ ∑ _L ∈ paths G z R r h, α^(h+1) := by
      refine sum_le_sum fun L hL => ?_
      rw [← path_length hL]
      exact forest_bound hd hρ hα he hr (mem_filter.mp hL).2
    _ ≤ G.constant*(1+R/r)^3*(steps G)^h * α^(h+1) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (path_count G hR hr z h) (pow_nonneg hα _)
    _ = _ := by rw [expense,mul_pow (steps G) α,pow_succ α h]; ring

def census (hd : Density B m M D) (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hD : 0 ≤ D)
    (he : (M+1)*ρ + arity G * α^2 ≤ α) (hr : 0 < r) (hR : 0 ≤ R)
    (z : E) (n h : ℕ) (ok : Finset T → Prop) :
    Census (2^m) D ρ (expense G R r α h) ok where
  family := roots G B m n z R r h
  bound := root_bound hd hρ hα he hr hR
  many := by
    intro w hw
    obtain ⟨L,hL,hw⟩ := mem_biUnion.mp hw
    exact forest_limited hd hD hr (mem_filter.mp hL).2 w hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
