module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Strong.Uniform

/-! The marked estimates improve from a provisional bound with the
same constant as all the other tests, positive/single.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan.Estimate

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ} {c : ℝ}
  (H : D.Estimate S p δ B a b c)
include H

variable {C : ℝ} {hp : 0 < p}

theorem input (hB : ((D.scores S).tests hp δ H.pos).Bounded S.chance.tree B) (I : Mark R) :
    (D.family S).Input p (Lift.test (I.label s w)) a (b * B * I.size^δ) := by
  have hI := Real.rpow_nonneg I.size_pos.le δ
  have hu := mul_nonneg (mul_nonneg H.bound H.lower) hI
  have he := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right H.bound H.provisional) hI
  have h := (D.scores S).bound hp δ H.pos hB I
  have hz : a * S.chance.tree.moment p ((D.scores S).moving I) ≤ b * B * I.size^δ := by
    refine (mul_le_mul_of_nonneg_left h H.pos.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.product H.lower) hI
  refine ⟨H.order,H.pos.le,H.small.trans (by norm_num),hu,fun ξ => ?_,fun ξ => ?_,
    (H.first_le I).strong,(H.second_le I).strong,?_,?_,fun hs ξ => H.short ξ hs,
    fun hs => (H.four I hs).strong⟩
  · exact (((H.static ξ).marked H.bound H.upper I).1).trans he
  · exact (((H.static ξ).marked H.bound H.upper I).2).trans he
  · exact (mul_le_mul_of_nonneg_left ((D.family S).pair_le H.order _ D.finish) H.pos.le).trans hz
  · exact (mul_le_mul_of_nonneg_left ((D.family S).triple_le H.order _ D.finish) H.pos.le).trans hz

theorem better (hB : ((D.scores S).tests hp δ H.pos).Bounded S.chance.tree B)
    (hc : Uniform p C) (hroom : C*b ≤ ε*(a/100)) :
    ((D.scores S).tests hp δ H.pos).Better S.chance.tree B ε := by
  refine (D.scores S).better hp δ H.pos (fun I => ?_) (fun k => ?_)
  · refine (hc.moving D S I (H.input hB I)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroom H.lower)
      (Real.rpow_nonneg I.size_pos.le δ)
  · exact (hc.phase D S H.bound H.static k).trans (mul_le_mul_of_nonneg_right
      (hroom.trans (le_mul_of_one_le_right ((mul_nonneg hc.nonneg H.bound).trans hroom)
        H.provisional)) (by positivity))

theorem three (hB : ((D.scores S).tests hp δ H.pos).Bounded S.chance.tree B)
    (I : Mark R) : One S.chance.tree p δ B (9*(a/100)) I (fun ξ =>
      Low.gapThree ((D.family S).F ξ) D.start (Lift.test (I.label s w))) := by
  refine ⟨fun _ => Low.root_nonneg _,fun ξ => H.gap_three ξ I,
    ((D.family S).triple_le H.order _ D.finish).trans (((D.scores S).bound hp δ H.pos hB I).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [H.pos] : a/100 ≤ 9*(a/100)) H.lower) (Real.rpow_nonneg I.size_pos.le δ)

theorem rest (hB : ((D.scores S).tests hp δ H.pos).Bounded S.chance.tree B)
    (I : Mark R) : One S.chance.tree p δ B (9*(a/100)) I (fun ξ =>
      Low.gapRest ((D.family S).F ξ) (D.g S ξ) site D.start (Lift.test (I.label s w))) := by
  refine ⟨fun _ => Low.root_nonneg _,fun ξ => H.gap_rest ξ I,
    ((D.family S).rest_le H.order _ D.finish).trans (((D.scores S).bound hp δ H.pos hB I).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [H.pos] : a/100 ≤ 9*(a/100)) H.lower) (Real.rpow_nonneg I.size_pos.le δ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan.Estimate
end
