module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Edge

/-! From the cost of insertions and the geometric terminal tests to the full column meter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}

namespace Column

variable (B : Column S V) (P : Panel B.site m J Λ ι) (I : Option (Set V))

local notation "c" => weight B.site m J Λ I

variable (a : Record K → ℝ)

/-- Prefix, separated increments and residual noise at a common cost. -/
structure LowCost : Prop where
  trail : ∀ ξ, ∀ k ≤ K, ‖Report.partialSum (B.trail c) k ξ‖ ≤ a ξ
  segment : ∀ ξ, ∑ i, ‖P.project i (∑ k : Fin K with P.lo i ≤ k.val ∧ k.val < P.hi i,
    B.trail c k ξ)‖ ^ 2 ≤ a ξ ^ 2
  low : ∀ ξ, B.lowPart c ξ ≤ a ξ ^ 2

/-- Only the readings strictly before the common stop are tested. -/
def Tested : Prop := ∀ ξ, ∃ e : ι → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ a ξ ^ 2 ∧
  ∀ i, ∀ k, P.lo i ≤ k → k ≤ P.hi i → k < S.time ξ → ‖P.project i (B.path c k ξ)‖^2 ≤ e i

/-- Exceptional steps have a vanishing cost at fixed geometry when the number of
reports increases. -/
def Exceptional : Prop := ∃ C : ℝ,
  (∀ k ξ, ∀ x : Walk.Entry V, x.1 ≤ J+1 → |B.read k ξ x| ≤ C) ∧
  (∀ ξ, (P.edge.card + 1 : ℝ) * edgePrice J Λ m C ≤ a ξ ^ 2)

variable {B P I a}

theorem LowCost.nonneg (h : B.LowCost P I a) (ξ : Record K) : 0 ≤ a ξ :=
  (norm_nonneg _).trans (h.trail ξ 0 (Nat.zero_le K))

/-- The stop may be triggered by the last step of any one of the tested groups. -/
theorem meter (hm : ∀ x, count B.site x K ≤ m) (hJ : J ≤ 2*m)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hγ : ∀ k ξ, B.γ k ξ ^ 2 ≤ τ/m)
    (h : B.LowCost P I a) (he : B.Exceptional P a) (hp : B.Tested P I a) :
    B.Meter P I τ (fun ξ => 10 * a ξ) := by
  obtain ⟨C,hb,hedge⟩ := he
  have hg (k : Fin K) (ξ : Record K) :=
    (hγ k ξ).trans (div_le_div_of_nonneg_right hτ' (Nat.cast_nonneg _))
  have hc : 0 ≤ edgePrice J Λ m C := edgePrice_nonneg
  have hcard : 0 ≤ (P.edge.card:ℝ) * edgePrice J Λ m C :=
    mul_nonneg (Nat.cast_nonneg _) hc
  refine ⟨hm,hJ,hτ,hγ,fun ξ k hk => (h.trail ξ k hk).trans ?_,
    fun ξ => (h.segment ξ).trans ?_,fun ξ => ?_,fun ξ => ?_⟩
  · linarith only [h.nonneg ξ]
  · nlinarith [sq_nonneg (a ξ)]
  · obtain ⟨e,he,hs,hp⟩ := hp ξ
    have hn (k : Fin K) (_ : k.val+1 = S.time ξ) : ‖B.noise c k ξ‖ ^ 2 ≤ 6 * a ξ ^ 2 := by
      have h₁ := B.edge_le (Λ := Λ) I hg hb {k} ξ
      rw [sum_singleton,card_singleton,Nat.cast_one,one_mul] at h₁
      linarith only [h₁,h.low ξ,hedge ξ,hcard,sq_nonneg (a ξ)]
    exact (B.projected P c ξ he hp (by positivity) hn (h.trail ξ)).trans (by
      linarith only [hs,sq_nonneg (a ξ)])
  · linarith only [B.edge_le (Λ := Λ) I hg hb P.edge ξ,h.low ξ,hedge ξ,hc,sq_nonneg (a ξ)]

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
