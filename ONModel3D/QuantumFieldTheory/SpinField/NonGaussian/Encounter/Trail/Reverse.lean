module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Reading

/-! Labelled bond copies can be removed in either order. This realizes
the reversal and reordering of complete open segments in the cut
configuration. It preserves loops, parallel bonds and zero-length
segments without special conventions at a marked site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge.Orientation Bridge.Loop

variable {I : Type} [DecidableEq I]
local notation "B" => List (I × I)

theorem depart_comm (a b : I) (F : I → I → B → ℝ) (l : B) :
    depart a l (fun x w => depart b w (F x)) =
      depart b l (fun y w => depart a w (fun x => F x y)) := by
  induction l generalizing F with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    simp only [depart,Bridge.Loop.depart_plus,depart_mul]
    rw [ih (fun x y w => F x y ((u,v)::w))]
    ring

theorem leg_symm (a b : I) : leg a b = leg b a := by simp [leg,eq_comm]

theorem direct_symm (a b : I) (f : B → ℝ) (l : B) :
    depart a l (fun x w => (leg x b : ℝ) * f w) =
      depart b l (fun x w => (leg a x : ℝ) * f w) := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    rw [depart, depart, ih (fun w => f ((u,v)::w)), leg_symm u b, leg_symm v b]
    ring

variable [Fintype I]

theorem link_add (a b : I) (f g : B → ℝ) :
    link a b (fun l => f l + g l) = fun l => link a b f l + link a b g l :=
  funext fun _ => read_add _ _ (fun _ => f) (fun _ => g) _

theorem link_mul (a b : I) (c : ℝ) (f : B → ℝ) :
    link a b (fun l => c * f l) = fun l => c * link a b f l :=
  funext fun _ => read_mul _ _ c (fun _ => f) _

theorem link_end (a b : I) (f : B → ℝ) (l : B) :
    link a b f l = (leg a b : ℝ) * f l +
      2⁻¹ * depart b l (fun y w => link a y f w) := by
  induction l using (measure (fun w : B => w.length)).wf.induction generalizing a with
  | h l ih =>
    rw [link_step a b f l]
    have hd := depart_congr (f := fun x w => link x b f w) a l
      (fun x w hw => ih w hw x)
    rw [hd, Bridge.Loop.depart_plus, depart_mul, direct_symm,
      depart_comm a b (fun x y w => link x y f w)]
    conv_rhs => simp only [link_step a _ f, Bridge.Loop.depart_plus, depart_mul]

theorem link_reverse (a b : I) (f : B → ℝ) : link a b f = link b a f := by
  funext l
  induction l using (measure (fun w : B => w.length)).wf.induction generalizing a with
  | h l ih =>
    rw [link_step a b f l, link_end b a f l, leg_symm a b]
    exact congrArg (fun t => (leg b a : ℝ) * f l + 2⁻¹ * t)
      (depart_congr a l fun x w hw => ih w hw x)

theorem depart_link (a c d : I) (F : I → B → ℝ) (l : B) :
    depart a l (fun x w => link c d (F x) w) =
      link c d (fun w => depart a w F) l := by
  induction l using (measure (fun w : B => w.length)).wf.induction generalizing c with
  | h l ih =>
    rw [link_step c d _ l]
    conv_lhs => simp only [link_step c d, Bridge.Loop.depart_plus, depart_mul]
    rw [depart_comm a c (fun x y w => link y d (F x) w)]
    exact congrArg (fun t => (leg c d : ℝ) * depart a l F + 2⁻¹ * t)
      (depart_congr c l fun y w hw => ih w hw y)

theorem link_comm (a b c d : I) (f : B → ℝ) :
    link a b (link c d f) = link c d (link a b f) := by
  funext l
  induction l using (measure (fun w : B => w.length)).wf.induction generalizing a with
  | h l ih =>
    rw [link_step a b _ l]
    have hd := depart_congr (f := fun x w => link x b (link c d f) w)
      a l (fun x w hw => ih w hw x)
    rw [hd,depart_link a c d (fun x => link x b f)]
    have hf : link a b f = fun w => (leg a b : ℝ) * f w +
        2⁻¹ * depart a w (fun x => link x b f) := funext (link_step a b f)
    rw [hf, link_add, link_mul, link_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
