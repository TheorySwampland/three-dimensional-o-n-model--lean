module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Departure

/-! Four labelled legs on a fixed list of bond copies. Following the
first positive leg either deletes a bond and moves that label, or pairs
it directly with a negative label at the same site. Comparing these
three sums gives the triangle inequality in `switch/identity.md` (2)
used by `large-charge/collisionlimit.md` (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics.PhaseDiagram XY

variable {I : Type}

namespace Orientation

/-- External character with positive legs at `a,b`, negative at `c,d`. -/
def four (a b c d : I) : Charge I := evaluation a * evaluation b / (evaluation c * evaluation d)

theorem four_move (a b c d x : I) :
    four a b c d * (evaluation x / evaluation a) = four x b c d := by
  rw [four,four,div_mul_div_comm,show evaluation a * evaluation b * evaluation x =
    evaluation x * evaluation b * evaluation a by ac_rfl,mul_div_mul_right_eq_div]

variable [DecidableEq I]

theorem four_at (a b c d : I) :
    AtSite a (four a b c d) (1 + leg a b - leg a c - leg a d) := by
  intro z
  let y : I → Circle := Pi.mulSingle a z
  change evaluation a y * evaluation b y / (evaluation c y * evaluation d y) = _
  simp only [y,evaluation_single,show leg a a = 1 by simp [leg],zpow_one,zpow_sub,zpow_add,
    div_eq_mul_inv,mul_inv]
  ac_rfl

variable [Fintype I]

theorem four_depart (l : List (I × I)) (a b c d : I) :
    (degree a l + (1 + leg a b - leg a c - leg a d : ℝ)) * orient l (four a b c d) =
      depart a l (fun x w => orient w (four x b c d)) := by
  have h := departure a _ _ l (four_at a b c d)
  push_cast at h
  unfold moved at h
  simpa only [four_move] using h

/-- A direct pairing at a coincident end can be read in another sector
by reversing the remaining pair. No division by a two-point value occurs. -/
theorem contact (l : List (I × I)) (a b c d : I) :
    (leg a d : ℝ) * orient l (four a b c d) =
      (leg a d : ℝ) * orient l (four a c b d) := by
  by_cases h : d = a
  · subst d
    have he : four a c b a = (four a b c a)⁻¹ := by
      rw [four,four,inv_div,mul_comm (evaluation b),mul_comm (evaluation c)]
    rw [he,orient_inv]
  · simp [leg,h]

theorem contact' (l : List (I × I)) (a b c d : I) :
    (leg a c : ℝ) * orient l (four a b c d) =
      (leg a c : ℝ) * orient l (four a d b c) := by
  rw [show four a b c d = four a b d c by rw [four,four,mul_comm (evaluation c)]]
  exact contact l a b d c

end Orientation

open Bridge.Orientation

/-- Triangle inequality for the three balanced sign assignments of four
labelled ends. The endpoints need not be distinct. -/
theorem orient_triangle [Fintype I] (l : List (I × I)) (a b c d : I) :
    orient l (evaluation a * evaluation b / (evaluation c * evaluation d)) ≤
      orient l (evaluation a * evaluation c / (evaluation b * evaluation d)) +
      orient l (evaluation a * evaluation d / (evaluation b * evaluation c)) := by
  classical
  change orient l (four a b c d) ≤ orient l (four a c b d) + orient l (four a d b c)
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction generalizing a with
  | h l ih =>
    have hm := depart_le (f := fun x w => orient w (four x b c d))
      (g := fun x w => orient w (four x c b d)) (h := fun x w => orient w (four x d b c))
      a l (fun x w hw => ih w hw x)
    rw [← four_depart,← four_depart,← four_depart] at hm
    have hp : 0 < degree a l + 1 + leg a b + leg a c + leg a d :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (degree_nonneg a l) zero_lt_one)
          (leg_nonneg a b)) (leg_nonneg a c)) (leg_nonneg a d)
    apply le_of_mul_le_mul_left _ hp
    have hq := mul_nonneg (leg_nonneg a b) (orient_nonneg l (four a c b d))
    have hr := mul_nonneg (leg_nonneg a b) (orient_nonneg l (four a d b c))
    linarith only [hm,contact l a b c d,contact' l a b c d,hq,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
