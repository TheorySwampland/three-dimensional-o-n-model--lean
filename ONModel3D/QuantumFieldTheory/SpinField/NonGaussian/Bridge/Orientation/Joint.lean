module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Visit

/-! The common visit of the two open trails in `switch/identity.md` (5).
When following any labelled end away from the mark, the requirement
that both trails visit the mark removes all direct pairings of that end.
The difference of the three balanced counts pays for the remaining
departures. This also covers several end labels at the mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics.PhaseDiagram XY

variable {I : Type}

namespace Orientation

/-- Charge of four positive labels with a common collecting site `x`. -/
def collect (a b c d x : I) : Charge I :=
  evaluation a * evaluation b * evaluation c * evaluation d / evaluation x ^ 4

theorem collect_move (a b c d x y : I) :
    collect a b c d x * (evaluation y / evaluation a) = collect y b c d x := by
  rw [collect,collect,div_mul_div_comm,show evaluation a * evaluation b * evaluation c *
    evaluation d * evaluation y = evaluation y * evaluation b * evaluation c * evaluation d *
    evaluation a by ac_rfl,mul_div_mul_right_eq_div]

section
variable [DecidableEq I]

theorem collect_at (a b c d x : I) (ha : x ≠ a) :
    AtSite a (collect a b c d x) (1 + leg a b + leg a c + leg a d) := by
  intro z
  let y : I → Circle := Pi.mulSingle a z
  change evaluation a y * evaluation b y * evaluation c y * evaluation d y /
    evaluation x y ^ 4 = _
  simp only [y,evaluation_single,show leg a a = 1 by simp [leg],
    show leg a x = 0 from ite_eq_right ha,zpow_add,zpow_one,zpow_zero,one_pow,div_one]

theorem collect_depart [Fintype I] (l : List (I × I)) (a b c d x : I) (ha : x ≠ a) :
    (degree a l + (1 + leg a b + leg a c + leg a d : ℝ)) * orient l (collect a b c d x) =
      depart a l (fun y w => orient w (collect y b c d x)) := by
  have h := departure a _ _ l (collect_at a b c d x ha)
  push_cast at h
  unfold moved at h
  simpa only [collect_move] using h

theorem depart_plus (a : I) (l : List (I × I)) (f g : I → List (I × I) → ℝ) :
    depart a l (fun y w => f y w + g y w) = depart a l f + depart a l g := by
  induction l generalizing f g with
  | nil => simp [depart]
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    specialize ih (fun y w => f y ((u,v)::w)) (fun y w => g y ((u,v)::w))
    simp only [depart]
    linear_combination ih

end

variable [Fintype I]

private def Joint (l : List (I × I)) (a b c d x : I) : Prop :=
  orient l (collect a b c d x) + orient l (four a b c d) ≤
    orient l (four a c b d) + orient l (four a d b c)

theorem four_flip (l : List (I × I)) (a b c d : I) :
    orient l (four a b c d) = orient l (four c d a b) := by
  rw [← orient_inv l (four a b c d),four,four,inv_div]

private theorem joint_swap (l : List (I × I)) (a b c d x : I) :
    Joint l a b c d x ↔ Joint l b a c d x := by
  unfold Joint
  rw [show collect b a c d x = collect a b c d x by rw [collect,collect,mul_comm (evaluation b)],
    show four b a c d = four a b c d by rw [four,four,mul_comm (evaluation b)],
    four_flip l b c a d,four_flip l b d a c,add_comm (orient l (four a d b c))]

private theorem joint_flip (l : List (I × I)) (a b c d x : I) :
    Joint l a b c d x ↔ Joint l c d a b x := by
  unfold Joint
  rw [show collect c d a b x = collect a b c d x by unfold collect; ac_rfl,
    four_flip l c d a b,
    show four c a d b = four a c b d by unfold four; ac_rfl,
    show four c b d a = four b c a d by unfold four; ac_rfl,
    four_flip l b c a d]

private theorem joint_away (l : List (I × I)) (a b c d x : I) (ha : x ≠ a)
    (ih : ∀ w : List (I × I), w.length < l.length → ∀ a b c d, Joint w a b c d x) :
    Joint l a b c d x := by
  classical
  have hm := depart_le (f := fun y w => orient w (collect y b c d x) + orient w (four y b c d))
    (g := fun y w => orient w (four y c b d)) (h := fun y w => orient w (four y d b c))
    a l (fun y w hw => ih w hw y b c d)
  rw [depart_plus a l (fun y w => orient w (collect y b c d x)) (fun y w => orient w (four y b c d)),
    ← collect_depart l a b c d x ha,← four_depart,← four_depart,← four_depart] at hm
  have hp : 0 < degree a l + 1 + leg a b + leg a c + leg a d :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (degree_nonneg a l) zero_lt_one)
        (leg_nonneg a b)) (leg_nonneg a c)) (leg_nonneg a d)
  unfold Joint
  apply le_of_mul_le_mul_left _ hp
  have hq := mul_nonneg (leg_nonneg a b) (orient_nonneg l (four a c b d))
  have hr := mul_nonneg (leg_nonneg a b) (orient_nonneg l (four a d b c))
  linarith only [hm,contact l a b c d,contact' l a b c d,hq,hr]

private theorem joint (l : List (I × I)) (a b c d x : I) : Joint l a b c d x := by
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction
      generalizing a b c d with
  | h l ih =>
    by_cases ha : x = a
    · by_cases hb : x = b
      · by_cases hc : x = c
        · by_cases hd : x = d
          · subst a b c d
            have he : collect x x x x x = four x x x x := by
              simp [collect,four,show evaluation x * evaluation x * evaluation x * evaluation x =
                evaluation x ^ 4 by rw [pow_succ,pow_succ,sq]]
            rw [Joint,he]
          · rw [joint_flip,joint_swap]
            exact joint_away _ _ _ _ _ _ hd ih
        · rw [joint_flip]
          exact joint_away _ _ _ _ _ _ hc ih
      · rw [joint_swap]
        exact joint_away _ _ _ _ _ _ hb ih
    · exact joint_away _ _ _ _ _ _ ha ih

end Orientation

open Bridge.Orientation

/-- The fixed-graph four-label visit is bounded by twice the pairing
weight for `ab|cd` in the normalization of the orientation fraction. -/
theorem orient_joint_le [Fintype I] (l : List (I × I)) (a b c d x : I) :
    orient l (evaluation a * evaluation b * evaluation c * evaluation d / evaluation x ^ 4) ≤
      orient l (evaluation a * evaluation c / (evaluation b * evaluation d)) +
      orient l (evaluation a * evaluation d / (evaluation b * evaluation c)) -
      orient l (evaluation a * evaluation b / (evaluation c * evaluation d)) :=
  le_sub_iff_add_le.mpr (joint l a b c d x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
