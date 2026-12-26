module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Add

/-! The drift price for an actual column gives both types of increment bounds. The pure
and mixed remainders can be paid in total variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ}
  {site : Fin K → V} {Λ : Scale V} {I : Option (Set V)} {τ : Record K → ℕ}

theorem Charge.of_total {F : Stream K V} {a : Record K → ℝ}
    (h : ∀ ξ, (∑ k : Fin K with k.val < τ ξ,
      norm 4 (Lift.cellRows site m J Λ I k (F ξ k))) ≤ a ξ) :
    Charge site m J Λ I τ F a := by
  intro z ξ
  rw [← sum_filter]
  exact (Schatten.norm_sum_le (by norm_num) _ _).trans
    ((sum_le_sum fun k _ => z.cell_le _ _ _ _ _ _ _).trans (h ξ))

namespace Column

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : Walk μ K}
  {S : Low.Stop T} (B : Column S V) [Fintype ι]

/-- The two remainder columns. -/
def pure : Stream K V := fun ξ k a _ => T.pureTrail B.Q B.F k ξ (B.v k ξ) a

def mixed : Stream K V := fun ξ k a _ => T.mixedTrail B.Q B.F k ξ (B.v k ξ) a

def full : Stream K V := fun ξ k a _ => B.drift k ξ a

local notation "c" => weight B.site m J Λ I

theorem full_charge {a b d : Record K → ℝ}
    (ha : Charge B.site m J Λ I S.time B.main a)
    (hb : Charge B.site m J Λ I S.time B.pure b)
    (hd : Charge B.site m J Λ I S.time B.mixed d) :
    Charge B.site m J Λ I S.time B.full (a+b+d) := by
  refine (((ha.scale (-1)).add hb).add hd).congr (fun ξ k hk => ?_) (fun ξ => ?_)
  · funext x e
    simp only [full,B.drift_live hk,pure,mixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul]
  · simp

omit [Fintype V] in
theorem full_eq (z : Mask K) (ξ : Record K) :
    vector (z.total (fun k => B.trail c k ξ)) =
      (∑ k : Fin K, if k.val < S.time ξ then
        Lift.cellRows B.site m J Λ I k (z.act B.full ξ k) else 0) := by
  ext a e
  simp only [Matrix.sum_apply,vector,of_apply,Mask.total]
  refine sum_congr rfl fun k _ => ?_
  by_cases hl : k.val < S.time ξ
  · rw [ite_eq_left hl]
    simp only [trail,Report.shift,Lift.cellRows,of_apply,Mask.act,full,weight]
    split_ifs
    · exact mul_left_comm _ _ _
    · rw [mul_zero]
  · rw [ite_eq_right hl]
    simp [trail,Report.shift,drift,Low.upTo,hl]

theorem priced (P : Panel B.site m J Λ ι) {a : Record K → ℝ}
    (h : Charge B.site m J Λ I S.time B.full a) (hl : ∀ ξ, B.lowPart c ξ ≤ a ξ ^ 2) :
    B.LowCost P I a := by
  have h₁ (ξ : Record K) (z : Mask K) :
      ‖z.total (fun k => B.trail c k ξ)‖ ≤ a ξ := by
    rw [← norm_vector,B.full_eq]
    exact h z ξ
  refine ⟨fun ξ k _ => ?_,fun ξ => P.segment_le _ (h₁ ξ),hl⟩
  rw [← Mask.before_sum]
  exact h₁ ξ _

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
