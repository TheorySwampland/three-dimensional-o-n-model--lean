module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The four original circles stay uniformly separated at every finer mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas

open Metric Set Filter
open Refined.Cell (chartRadius envelope)
open Refined.Congruence
open scoped Classical Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {a b i o d u δ R : ℝ} {c : ℂ}
    {K J : Finset (ℂ × ℝ)}

def borders (u : ℝ) (c : ℂ) (b i o : ℝ) : Finset (ℂ × ℝ) :=
  {(0,chartRadius u),(c,o),(c,b),(c,i)}

theorem card : (borders u c b i o).card ≤ 4 := by
  unfold borders
  apply (Finset.card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le ..).trans
  apply Nat.succ_le_succ
  exact (Finset.card_insert_le ..).trans (by simp)

theorem bounds (hp : Pair M u c b δ i o) (hs : 64*δ ≤ 1) :
    o + dist c 0 ≤ 3 :=
  by linarith only [hp.target.room,hp.right.2,hs]

private theorem enlarge {x : ℂ × ℝ}
    (g : Catalog a 12 (J : Set (ℂ × ℝ))) (hc : ‖x.1‖ ≤ 12) (hr : x.2 ≤ 12)
    (hp : a^4 ≤ x.2) (he : ∀ j ∈ J, a^4 ≤ x.2 - j.2) :
    Catalog a 12 ((insert x J : Finset (ℂ × ℝ)) : Set (ℂ × ℝ)) := by
  have hx : Catalog a 12 ({x} : Set (ℂ × ℝ)) := by
    refine ⟨?_,?_,?_⟩
    · rintro _ rfl
      exact ⟨hc,hr⟩
    · rintro _ rfl
      exact hp
    rintro _ rfl _ rfl hn
    exact (hn rfl).elim
  rw [Finset.coe_insert,← singleton_union]
  apply hx.joined g
  rintro _ rfl j hj
  rw [Prod.dist_eq,Real.dist_eq]
  exact le_max_of_le_right ((he j hj).trans (le_abs_self _))

theorem base (hp : Pair M u c b δ i o) (hs : 64*δ ≤ 1) (hb : 128*δ ≤ b)
    (ha : 0 < a) (h : a ≤ δ) :
    Catalog a 12 (borders u c b i o : Set (ℂ × ℝ)) := by
  have hl := (Dyadic.fourth_le ha (by linarith only [hs,h])).trans h
  have h₀ := hp.step
  have h₁ := hp.left
  have h₂ := hp.right
  have h₃ := bounds hp hs
  have hc : ‖c‖ ≤ 12 := by
    rw [← dist_zero_right]
    linarith only [h₃,hp.target.positive,hp.cuts.upper]
  have ho : o ≤ 3 := by linarith only [h₃,(dist_nonneg : 0 ≤ dist c 0)]
  have h₄ := Cell.chart_large hp.target.ratio
  have hm : chartRadius u ≤ 12 := by
    unfold chartRadius
    linarith only [hp.target.ratio.2]
  unfold borders
  refine enlarge ?_ (by simp) hm (by change a^4 ≤ chartRadius u; linarith only [hl,hs,h₄]) ?_
  · refine enlarge ?_ hc (by linarith only [ho]) (by change a^4 ≤ o; linarith only [hl,h₂.1,hb,h₀]) ?_
    · refine enlarge ?_ hc (by linarith only [ho,h₂.1,h₀]) (by change a^4 ≤ b; linarith only [hl,hb,h₀]) ?_
      · refine ⟨?_,?_,?_⟩
        · simp only [Finset.coe_singleton]
          rintro _ rfl
          exact ⟨hc,by linarith only [ho,h₂.1,h₁.1,h₀]⟩
        · simp only [Finset.coe_singleton]
          rintro _ rfl
          change a^4 ≤ i
          linarith only [hl,hb,h₁.2,h₀]
        simp only [Finset.coe_singleton]
        rintro _ rfl _ rfl hn
        exact (hn rfl).elim
      simp only [Finset.mem_singleton,forall_eq]
      linarith only [hl,h₁.1,h₀]
    simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
    constructor <;> linarith only [hl,h₂.1,h₀,h₁.1]
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,h₄,ho,h₂.1,h₁.1,h₀,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas
end
