module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Finish.Method

/-! Use the cap on each protected prefix, including the final sweep of the active face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Finish

open MeasureTheory Finset Report Ladder
open Schatten (live)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L K : ℕ} {A s w : ℝ} {P : Protocol ↥(slab s w R) K} {I : Type}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {𝒯 : Test i j ν R L (lastOrder A R) A P I}

theorem joint_fence {D cost budget δ v z : ℝ} (hc : Pieces 𝒯 D cost budget)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hA : 4 + 402/δ ≤ A) (hL : 10 ≤ L) (hL' : (2:ℝ) ^ (A+1) ≤ L)
    (h : Keeping P (signal i j _) 𝒯.pass g) (hq : Regular (signal i j (slab s w R)) ν.toMeasure)
    (hg : (P.total (signal i j _) ν.toMeasure fun ξ σ => 1 - g K ξ σ) ≤ cost)
    (hv : ∀ r, L ≤ r → r ≤ lastOrder A R → (r:ℝ) ^ (-0.03:ℝ) ≤ v) (hv1 : v ≤ 1)
    {inner : ℕ → Record K → Prop} (hi : ∀ k, Known k (inner k))
    (hl : ∀ k < K, ∀ ξ,
      (∀ t ≤ k, Exterior P (signal i j _) ν.toMeasure (g K) z t ξ ∧ inner t ξ) →
        Current P k (center P (signal i j _) ν.toMeasure (g K) k ξ)
          (scaled i j ν R (slab s w R)) δ)
    (b : Guard P (signal i j _) ν.toMeasure (g K) z
      (allow P (signal i j _) ν.toMeasure (g K) z inner (Fence 𝒯 h hq D v)))
    {ι : Type} [Fintype ι] (W : Threshold ι K)
    (ht : ∀ ξ, ¬ inner ((b.system h hq).time ξ) ξ → ∃ i, W.level i ≤ W.X i ξ)
    {ε : ℝ} (hε : ε < 1) (himp : W.Improves (b.system h hq).chance.tree ε) :
    let act := allow P (signal i j _) ν.toMeasure (g K) z inner (Fence 𝒯 h hq D v)
    P.mean (signal i j _) ν.toMeasure (fun ξ => if ∀ k < K, live act k ξ then 0 else 1) ≤
      (8 + 2/z) * cost + budget + 2 * W.cost ε := by
  obtain ⟨bad,hbad,hcost,hs⟩ := hc.fence hN hij hR hδ hδ' hA hL hL' h hq hg hv hv1
  refine (joint_stop h hq hi b hbad ?_ W ht hε himp).trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hg (by have := b.pos; positivity)) hcost) le_rfl)
  intro ξ hξ k hk hprev
  exact hs ξ hξ k fun l hle => ⟨le_trans (by norm_num) (hprev l hle).1.1,
    hl l (hle.trans_lt hk) ξ (fun t ht => hprev t (ht.trans hle))⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Finish
end
