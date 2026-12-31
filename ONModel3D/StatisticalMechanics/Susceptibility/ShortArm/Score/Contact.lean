module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score.Split
import Mathlib.Tactic

/-! A contact in the outer subgraph is a new site of the full cluster
at the next radius. The difference of the two expectations retains this
information even for mixed prescribed signs. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score

open ExternalField
open ShortArm.Flag (Bond bonds)
open Cut (mass contacts count outer)

variable {N : ℕ+} {β : ℝ}

theorem mean_mono (hβ : 0 ≤ β) (a : Fin N) (R : ℕ) (w : Profile N)
    {F G : Finset Bond → ℝ} (hf : ∀ A ⊆ bonds (box R), F A ≤ G A) :
    LeeYang.mean (action β (box R) w 0) (Flag.test β a (box R) F) ≤
      LeeYang.mean (action β (box R) w 0) (Flag.test β a (box R) G) := by
  have hp := LeeYang.partition_pos (Mixed.continuous_action β (box R) w 0)
  apply le_of_mul_le_mul_right _ hp
  rw [← normalize,← normalize]
  exact mono hβ continuous_const (fun _ => zero_le_one) hf

theorem nonneg (hβ : 0 ≤ β) (a : Fin N) (R : ℕ) (w : Profile N) (t : ℕ) :
    0 ≤ average β a R w t := by
  have h := mean_mono hβ a R w (F := fun _ => 0)
    (G := count R t) fun A _ => Cut.count_nonneg R t A
  simpa only [average,LeeYang.mean,Flag.test,Flag.draw_zero,zero_mul,
    MeasureTheory.integral_zero,zero_div] using h

theorem monotone (hβ : 0 ≤ β) (a : Fin N) (R : ℕ) (w : Profile N) :
    Monotone (average β a R w) :=
  fun _ _ ht => mean_mono hβ a R w fun A _ => Cut.count_mono R A ht

theorem bounded (hβ : 0 ≤ β) (a : Fin N) (R : ℕ) (w : Profile N) :
    average β a R w R ≤ (box R).card := by
  have hp := LeeYang.partition_pos (Mixed.continuous_action β (box R) w 0)
  apply le_of_mul_le_mul_right _ hp
  rw [average,← normalize,← total β a (box R) w,← smul]
  exact mono hβ continuous_const (fun _ => zero_le_one)
    fun A _ => (Cut.count_le R R A).trans_eq (mul_one _).symm

theorem difference (hβ : 0 ≤ β) (a : Fin N) (R r : ℕ) (w : Profile N) :
    let B := outer (box R) (box r)
    ∑ D ∈ B.powerset, (contacts R r D : ℝ) * mass β a (box R) w B D (fun _ => 1) ≤
      (average β a R w (r+1) - average β a R w r) * LeeYang.partition (action β (box R) w 0) := by
  let B := outer (box R) (box r)
  have hs := outside (β := β) (a := a) (w := w) (ψ := fun _ => 1)
    continuous_const (outer_sub (box R) (box r)) (fun D => (contacts R r D : ℝ))
  dsimp only
  rw [← hs,average,average,sub_mul,← normalize,← normalize,← sub continuous_const]
  exact mono hβ continuous_const (fun _ => zero_le_one)
    fun _ _ => Cut.contacts_le R r Finset.inter_subset_left

theorem total_contacts (hβ : 0 ≤ β) (a : Fin N) (R r : ℕ) (w : Profile N) :
    let B := outer (box R) (box r)
    ∑ D ∈ B.powerset, (contacts R r D : ℝ) * mass β a (box R) w B D (fun _ => 1) ≤
      average β a R w (r+1) * LeeYang.partition (action β (box R) w 0) :=
  (difference hβ a R r w).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (nonneg hβ a R w r))
    (LeeYang.partition_pos (Mixed.continuous_action _ _ _ _)).le)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score
