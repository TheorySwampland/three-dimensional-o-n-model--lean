module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Truncate
import Mathlib.Tactic.Ring

/-! Reveal the near slab one cell at a time. The common local
truncation never sees the opposite slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory

open Finset
open Reflect.Trial (loss loss_add loss_zero loss_nonneg loss_test loss_triangle increment increment_measurable)
open Angle (TruncatesAt)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N t n : ℕ} {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ]
    {P : Sensor A 0 L} {E : ℝ} {T K J : Finset Site} {i : Site}

theorem paired (ht : TruncatesAt P μ t n E) (hi : i ∈ box n) (hT : T ⊆ box N)
    (hJ : ∀ j ∈ J, j ∉ StatisticalMechanics.move i (box t)) :
    (∫ q, loss (increment P (Carrier.extend q.1) T i q.2 -
      increment P (Carrier.extend q.1) (T \ J) i q.2) ∂μ) ≤ 2*E := by
  let W := StatisticalMechanics.move i (box t)
  have hd : (T \ J) ∩ W = T ∩ W := by
    ext j
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hj => hJ _ hj h.2⟩,h.2⟩⟩
  rw [two_mul]
  refine (loss_triangle (increment_measurable P N T i)
    (increment_measurable P N (T ∩ W) i) (increment_measurable P N (T \ J) i)).trans
      (add_le_add (ht i hi T hT) ?_)
  rw [← hd]
  simp_rw [loss,abs_sub_comm (increment P _ ((T \ J) ∩ W) _ _)]
  exact ht i hi _ (sdiff_subset.trans hT)

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem append_cell (P : Sensor A 0 L) (x : Site → A) (T K J : Finset Site) (i : Site) (σ : Ω) :
    mixedLoad P x T (insert i K) J σ =
      mixedLoad P x T K J σ + (increment P x (T \ K) i σ - increment P x ((T \ K) \ J) i σ) := by
  have e : T \ insert i K = (T \ K).erase i := by
    ext j
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  have e' : T \ (insert i K ∪ J) = ((T \ K) \ J).erase i := by
    ext j
    simp only [mem_sdiff,mem_insert,mem_erase,mem_union]
    tauto
  have e'' : T \ (K ∪ J) = (T \ K) \ J := by
    ext j
    simp only [mem_sdiff,mem_union]
    tauto
  rw [mixedLoad,mixedLoad,e,e',e'',Reflect.Trial.increment,Reflect.Trial.increment]
  ring

set_option maxHeartbeats 600000 in
theorem mixed_loss (ht : TruncatesAt P μ t n E) (hK : K ⊆ box n)
    (hT : T ⊆ box N) (hJ : ∀ i ∈ K, ∀ j ∈ J, j ∉ StatisticalMechanics.move i (box t)) :
    (∫ q, loss (mixedLoad P (Carrier.extend q.1) T K J q.2) ∂μ) ≤ K.card * (2*E) := by
  have hm (S : Finset Site) : Measurable (fun q : Word A N × Ω =>
      mixedLoad P (Carrier.extend q.1) T S J q.2) :=
    measurable_from_prod_countable_right fun x =>
      (((measurable_load P (Carrier.extend x) T).sub (measurable_load P (Carrier.extend x) (T \ S))).sub
        (measurable_load P (Carrier.extend x) (T \ J))).add (measurable_load P (Carrier.extend x) (T \ (S ∪ J)))
  induction K using Finset.induction_on with
  | empty => simp [mixedLoad,loss_zero]
  | @insert i K hi ih =>
    have h₁ := ih (subset_insert _ _ |>.trans hK) (fun j hj => hJ j (mem_insert_of_mem hj))
    have h₂ := paired ht (hK (mem_insert_self _ _)) (sdiff_subset.trans hT : T \ K ⊆ box N)
      (hJ i (mem_insert_self _ _))
    have ha := (loss_test (hm K)).integrable μ
    have hb := (loss_test ((increment_measurable P N (T \ K) i).sub
      (increment_measurable P N ((T \ K) \ J) i))).integrable μ
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine le_trans ?_ (add_le_add h₁ h₂)
    refine le_trans ?_ (integral_add ha hb).le
    refine integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _)
      (ha.add hb) (.of_forall fun q => ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [append_cell]
    exact loss_add _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
