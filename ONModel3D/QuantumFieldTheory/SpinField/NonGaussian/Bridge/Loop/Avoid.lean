module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Linear

/-! Deleting the closed loops meeting one site preserves every reading
of the remaining open trail, including the event of a visit elsewhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop

open Bridge.Orientation

variable {I : Type} [DecidableEq I]
local notation "B" => List (I × I)

def avoid (y : I) (f : List I → ℝ) (t : List I) : ℝ :=
  if y ∈ t then 0 else f t

/-- The remaining graph and its prescribed labels miss the disclosed site. -/
def off (y : I) (r : B) (ends : List I) : ℝ :=
  if degreeNat y r = 0 ∧ y ∉ ends then 1 else 0

theorem off_move {y a x : I} {l w : B} (ha : y ≠ a) (hd : Deletes l w a x) (b : I) :
    off y l [a,b] = off y w [x,b] := by
  by_cases h : y = x
  · subst x
    simp [off,hd y,Ne.symm ha]
  · simp [off,hd y,ha,h,Ne.symm ha,Ne.symm h]

variable [Fintype I]

def remainder (y : I) (l : B) (a b : I) (f : List I → ℝ) : ℝ :=
  off y l [a,b] * marked l a b f

theorem remainder_step {a y : I} (ha : y ≠ a) (l : B) (b : I) (f : List I → ℝ) :
    remainder y l a b f = (leg a b : ℝ) * residual y l * f [a] +
      2⁻¹ * depart a l (fun x w => remainder y w x b (fun t => f (a::t))) := by
  have ht : off y l [a,b] * ((leg a b : ℝ) * vac l * f [a]) =
      (leg a b : ℝ) * residual y l * f [a] := by
    by_cases he : b = a
    · subst b
      by_cases h : degreeNat y l = 0 <;> simp [off,residual,h,ha]
    · simp [leg,he]
  rw [remainder, marked_step, mul_add, ht, mul_left_comm _ (2⁻¹ : ℝ), ← depart_mul]
  refine congrArg (_ + ·) (congrArg ((2 : ℝ)⁻¹ * ·) ?_)
  apply depart_congr_del
  intro x w _ hd
  rw [off_move ha hd, remainder]

theorem marked_avoid_split (y : I) (l : B) (a b : I) (f : List I → ℝ) :
    marked l a b (avoid y f) =
      split l (fun d r => closed y d * remainder y r a b f) := by
  induction l using (measure (fun w : B => w.length)).wf.induction generalizing a f with
  | h l ih =>
    by_cases ha : y = a
    · subst a
      have he : split l (fun _ _ => (0 : ℝ)) = 0 := by
        simpa only [zero_mul] using split_mul l 0 (fun _ _ => 1)
      rw [marked_step]
      simp only [avoid,List.mem_cons_self,ite_true,mul_zero,marked,trail_zero,depart_zero,
        add_zero,remainder,off,not_true_eq_false,and_false,
        ite_false,zero_mul,he]
    have hdep : depart a l (fun x w => marked w x b (fun t => avoid y f (a::t))) =
        split l (fun d r => closed y d *
          depart a r (fun x w => remainder y w x b (fun t => f (a::t)))) := by
      have ht (t) : avoid y f (a::t) = avoid y (fun u => f (a::u)) t := by
        simp [avoid,ha]
      simp_rw [ht]
      refine Eq.trans ?_ ((depart_split_right a l (fun x d r =>
        closed y d * remainder y r x b (fun t => f (a::t)))).trans ?_)
      · exact depart_congr a l fun x w hw => ih w hw x _
      · exact split_congr l fun d r _ => depart_mul a r (closed y d) _
    have he : avoid y f [a] = f [a] := by simp [avoid,ha]
    rw [marked_step,he,hdep,vac_split]
    rw [mul_comm _ (f [a]),← split_mul,← split_mul,← split_mul,← split_add]
    refine split_congr l fun d r _ => ?_
    rw [remainder_step ha]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop
end
