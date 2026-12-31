module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Pair

/-! Compare full and local changes by summing the adjacent centered restrictions. The transfer cost is paid once for each radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics NonGaussian
open Recovery.Letter (Word)
open Tier (Route)
open Meet.Taylor (table logChange)
open Real (log exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {F U A : Type} [Fintype F] [Fintype U] [Fintype A]
    [MeasurableSpace F] [MeasurableSingletonClass F] [Nonempty F]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {s n N k l j : ℕ} {p q : Marginals F} {J : F → Law U}
    {b : U → A} {G : Book F U} {μ : Schedule} {r : Route A F}
    {B a d D : ℝ} {v : Site} {f g : Word F s → ℝ}

theorem Relay.step (h : Relay P μ r J b G p q k s N) (hj : s ≤ j) (hn : j+1 ≤ N) :
    Moment (tape (q (j+1)) J) k (P.err 6) (fun x =>
      changeAt G μ (p (j+1)) 0 x - placed (changeAt G μ (p j) 0) (j+1) 0 x) := by
  have hw : StatisticalMechanics.move 0 (box j) ⊆ box (j+1) := by
    rw [Tier.move_zero]
    exact box_subset (Nat.le_succ _)
  have hz : (0:Site) ∈ box j := Critical.mem_box_norm.mpr (by simp)
  have hs := h.large.trans hj
  have hl : Window (j+1) j 0 (StatisticalMechanics.move 0 (box j)) := by
    refine ⟨hs,by omega,by omega,?_,hw,.inl rfl⟩
    simpa only [add_zero] using (mem_move 0 0).mpr hz
  have he := h.track.change_crop (h.source hw) μ hz
  simp only [add_zero] at he
  simpa only [placed,dite_eq_left hw,localChange,he] using h.estimate hn hj hl

def carriedChange (μ : Schedule) (G : Book F U) (p : Marginals F) (N : ℕ) (v : Site) (j : ℕ) :=
  placed (changeAt G μ (p j) 0) N v

theorem Relay.carried (h : Relay P μ r J b G p q k s N)
    (hj : s ≤ j) (hn : j+1 ≤ N) (hv : StatisticalMechanics.move v (box (j+1)) ⊆ box N) :
    Moment (tape (q N) J) k (P.err 6) (fun x =>
      carriedChange μ G p N v (j+1) x - carriedChange μ G p N v j x) := by
  have hw : StatisticalMechanics.move 0 (box j) ⊆ box (j+1) := by
    rw [Tier.move_zero]
    exact box_subset (Nat.le_succ _)
  have he := placed_crop hv hw (changeAt G μ (p j) 0)
  rw [add_zero] at he
  have hh := (((h.target hv).tape_crop J).moment _).mpr (h.step hj hn)
  rw [carriedChange,carriedChange,← he]
  simpa only [placed,dite_eq_left hv,Function.comp_apply] using hh

theorem Relay.descent (h : Relay P μ r J b G p q k s N)
    (hl : s ≤ l) (hn : l ≤ N) (hv : StatisticalMechanics.move v (box l) ⊆ box N) :
    Moment (tape (q N) J) k (P.err 7) (fun x =>
      carriedChange μ G p N v l x - carriedChange μ G p N v s x) := by
  have hc : ((Ico s l).card:ℝ) ≤ P.H := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (by omega : l-s ≤ N+1)).trans h.within.length
  refine (Moment.total (Ico s l) h.pos hc
    (F := fun j x => carriedChange μ G p N v (j+1) x - carriedChange μ G p N v j x)
    (i := 6) ?_).dom fun x => le_of_eq (congrArg abs (Finset.sum_Ico_sub
      (fun j => carriedChange μ G p N v j x) hl).symm)
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  exact h.carried hj (by omega) ((map_subset_map.mpr (box_subset hj')).trans hv)

theorem Relay.center (h : Relay P μ r J b G p q k s N) (hn : s ≤ N) :
    Moment (tape (q N) J) k (P.err 7) (fun x =>
      changeAt G μ (p N) 0 x - placed (changeAt G μ (p s) 0) N 0 x) := by
  have hw : StatisticalMechanics.move 0 (box N) ⊆ box N := by rw [Tier.move_zero]
  have he : carriedChange μ G p N 0 N = changeAt G μ (p N) 0 := by
    funext x
    rw [carriedChange,placed,dite_eq_left hw]
    exact congrArg _ (funext fun i => congrArg x (Subtype.ext (zero_add i.val)))
  rw [← he]
  exact h.descent hn le_rfl hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
