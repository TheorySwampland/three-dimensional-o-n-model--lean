module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Coin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Payment
import Mathlib.Tactic.Ring

/-! The physical lexicographic charge differs from the active
charge by a constant equal to the change in uniform reference mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo mix mix_in mix_out)
open Meet.Reading (project)
open Real (log exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] {L : ℕ} {P : Sensor F 0 L} {K : F → Law C}
    {ν : ProbabilityMeasure Ω} {S W V U : Finset Site}

open Tier (earlier)
open Schedule (lexBefore lex)

variable [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]

def referenceCost (F C : Type) [Fintype F] [Fintype C] :=
  log ((Fintype.card F:ℝ)⁻¹) - log ((Fintype.card C:ℝ)⁻¹)

omit [MeasurableSpace F] [MeasurableSingletonClass F] [Nonempty F] [Nonempty C] in
theorem reference_change {v : Site} (hv : v ∈ V) (hs : v ∉ S) :
    (∑ i ∈ V, log (coin F C S i)) - (∑ i ∈ V, log (coin F C (insert v S) i)) =
      referenceCost F C := by
  rw [← sum_sub_distrib,sum_eq_single_of_mem v hv]
  · simp only [referenceCost,coin,ite_eq_right hs,ite_eq_left (mem_insert_self v S)]
  intro i _ hi
  simp [coin,hi]

private theorem record_log (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (x : ↥V → F × C) {T : Set Site} {S : Finset Site} (ht : ∀ i ∈ V, i ∈ T ↔ i ∈ S) :
    log ((field ν (mix P (coarse P K) T) V).mass x) =
      page K V (field ν P V) x V S + ∑ i ∈ V, log (coin F C S i) := by
  refine Eq.trans ?_ (mixed_log ν P K (Subset.refl V) x S)
  refine congrArg log (integral_congr_ae (.of_forall fun σ => prod_congr rfl fun i _ => ?_))
  by_cases hi : i.val ∈ T
  · rw [mix_in hi,mix_in (mem_coe.mpr ((ht _ i.property).mp hi))]
    rfl
  rw [mix_out hi,mix_out (show i.val ∉ (S : Set Site) from mt (ht _ i.property).mpr hi)]
  rfl

theorem bill_change (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    {v : Site} (hv : v ∈ V) (x : ↥V → F × C) :
    bill ν P (coarse P K) V v x =
      changeAt (page K) lex (field ν P V) v x + referenceCost F C := by
  have hi : ∀ i ∈ V, i ∈ earlier v ↔ i ∈ lexBefore V v := fun _ h => by simp [lexBefore,h]
  have hi' : ∀ i ∈ V, i ∈ insert v (earlier v) ↔ i ∈ insert v (lexBefore V v) := by
    intro i h
    rw [Set.mem_insert_iff,mem_insert,hi i h]
  have hn : v ∉ lexBefore V v := fun h => lt_irrefl (toLex v) ((hi v hv).mpr h)
  rw [bill,record_log ν P K x hi,record_log ν P K x hi',add_sub_add_comm,
    reference_change hv hn]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
