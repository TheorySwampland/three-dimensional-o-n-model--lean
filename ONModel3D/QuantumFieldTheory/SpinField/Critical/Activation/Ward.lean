module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.ProductRule

/-! The marked terms of the Ward identity in os/vector/activate.md.
Remove the marked window before estimating its transverse pair. The
factor large / small compares the two partition functions uniformly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T α : Type} [AddCommGroup T] [Fintype T] {k : ℕ}
  {g : Weight T i j} {β : ℝ} {q : Site →+ T}

namespace Table

variable (P : Table α T i j k) (e : Residual i j)

theorem avg_added (β : ℝ) (q : Site →+ T) (hg : IsChargeWeight i j g)
    (S : Finset α) (F : PeriodicConfig N T → ℝ) :
    avg β q g (fun η => F η * multiplier (P.added S) η) =
      P.ratio β q g S * avg β q (P.active g S) F := by
  rw [active,avg_reweight _ _ hg]
  exact (mul_div_cancel₀ _ (P.ratio_pos β q hg S).ne').symm

theorem avg_root_total (β : ℝ) (q : Site →+ T) (hg : IsChargeWeight i j g)
    (S : Finset α) (u : T) :
    avg β q g (fun η => P.root S u η * total i η) =
      P.ratio β q g S * row (P.pair β q g) u S := by
  have he : (fun η => P.root S u η * total i η) =
      (fun η => (∑ v, yy i u v η) * multiplier (P.added S) η) := by
    funext η
    simp only [root,total,yy,component,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [he,P.avg_added β q hg,avg_sum β q (P.admissible_active hg S) _ (yy i u)
    (fun v _ => continuous_yy _ _ _)]
  rfl

variable [DecidableEq α]

theorem ratio_erase (β : ℝ) (q : Site →+ T) (hg : IsChargeWeight i j g)
    {S : Finset α} {x : α} (hx : x ∈ S) :
    P.ratio β q g (S.erase x) * large k ≤ P.ratio β q g S * removalRate k := by
  have he := P.ratio_insert β q hg (Finset.notMem_erase x S)
  rw [Finset.insert_erase hx] at he
  have hb := (P.reading_bounds β q hg x (S.erase x)).1
  have hw := mul_le_mul_of_nonneg_left hb (P.ratio_pos β q hg (S.erase x)).le
  rw [← he] at hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (removalRate_nonneg k))
  rw [mul_assoc,removalRate,mul_div_cancel₀ _ (small_pos _).ne']

theorem avg_marked_le (hp : PositivePairs β q i j) (hg : IsChargeWeight i j g)
    {S : Finset α} (u : T) {x : α} (hx : x ∈ S) (t : Fin k) :
    avg β q g (P.marked e S u x t) ≤ P.ratio β q g S *
      (removalRate k * P.pair β q g u (P.site x t) (S.erase x)) := by
  let f := omitLeg (P x) t
  let v := P.site x t
  let U := S.erase x
  let a := P.active g U
  let H := fun η => yy i u v η * multiplier f η
  have hf : IsChargeWeight i j f := admissible_omit _ _
  have ha : IsChargeWeight i j a := P.admissible_active hg _
  have hn : 0 ≤ avg β q a H :=
    hp.weighted ha u v (projected f) (continuous_projected hf) fun w => (projected_pos hf w).le
  have hc : avg β q a H ≤ large k * kernel β q a u v :=
    hp.compare ha hf (fun w => (projected_partial (P x) (Finset.univ.erase t) w).2) u v
  change avg β q g (fun η => (P x t).speed e * (H η * multiplier (P.added U) η)) ≤ _
  rw [avg_const_mul,P.avg_added β q hg]
  have hspeed := le_of_abs_le ((P x t).speed_le e)
  have hr := P.ratio_pos β q hg U
  refine (mul_le_of_le_one_left (mul_nonneg hr.le hn) hspeed).trans ?_
  refine (mul_le_mul_of_nonneg_left hc hr.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (P.ratio_erase β q hg hx) (hp.nonneg ha u v)

theorem avg_response_le (hp : PositivePairs β q i j) (hg : IsChargeWeight i j g)
    (S : Finset α) (u : T) :
    avg β q g (P.response e S u) ≤ P.ratio β q g S *
      (1 + removalRate k * ∑ x ∈ S, block P.site (P.pair β q g) u x (S.erase x)) := by
  let X := fun η => component e.val u η * multiplier (P.added S) η
  let Y := fun x η => ∑ t, P.marked e S u x t η
  have hX : Continuous X := (continuous_component e.val u).mul
    (continuous_multiplier (P.admissible_added S))
  have hY (x : α) : Continuous (Y x) :=
    continuous_finsetSum _ fun t _ => P.continuous_marked e S u x t
  have hsum : Continuous fun η => ∑ x ∈ S, Y x η := continuous_finsetSum S fun x _ => hY x
  change avg β q g (fun η => X η + ∑ x ∈ S, Y x η) ≤ _
  rw [avg_add β q hg hX hsum,avg_sum β q hg S Y (fun x _ => hY x),mul_add,mul_one,
    Finset.mul_sum,Finset.mul_sum]
  apply add_le_add
  · unfold X
    rw [P.avg_added β q hg]
    exact mul_le_of_le_one_right (P.ratio_pos β q hg S).le
      (avg_bounds β q (P.admissible_active hg S) (continuous_component e.val u)
        (fun η => abs_le.mp (abs_coord_le e.val (η u)))).2
  · apply Finset.sum_le_sum
    intro x hx
    unfold Y block
    rw [avg_sum β q hg _ (P.marked e S u x) (fun t _ => P.continuous_marked e S u x t),
      Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => P.avg_marked_le e hp hg u hx t

theorem ward (hp : PositivePairs β q i j) (A : Finset α) (h : ℝ) :
    WardBound A P.site (P.pair β q (homogeneous T e h)) h (removalRate k) := by
  intro u S _
  have hg := admissible_homogeneous T e h
  have hv := P.variation e S u β q h
  rw [P.avg_root_total β q hg,mul_left_comm] at hv
  apply le_of_mul_le_mul_left _ (P.ratio_pos β q hg S)
  exact hv.ge.trans (P.avg_response_le e hp hg S u)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
