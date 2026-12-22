module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Weight

/-! Expose only cycles touching `y`. Whenever an open strand closes at
`y`, choose the next departure there. If no half-edge remains at `y`,
the only admissible exposed remainder is the empty list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop

open Bridge.Orientation

variable {I : Type} [DecidableEq I]
local notation "B" => List (I × I)

/-- First component counts closed collections of the exposed cycles.
The second counts a strand returning to `y` followed by such a collection.
The fuel bounds the number of bond deletions, independently of labels. -/
def revealAux (y : I) : ℕ → B → ℝ × (I → ℝ)
  | 0,_ => (0,fun _ => 0)
  | n+1,l =>
    let start := fun a => depart a l (fun x w => (revealAux y n w).2 x)
    let closed := if l = [] then 1 else start y / degree y l
    (closed,fun a => leg a y * closed + 2⁻¹ * start a)

def closed (y : I) (l : B) : ℝ := (revealAux y (l.length+1) l).1

def strand (y : I) (l : B) (a : I) : ℝ := (revealAux y (l.length+1) l).2 a

theorem depart_strand (y : I) (l : B) (a : I) :
    depart a l (fun x w => (revealAux y l.length w).2 x) =
      depart a l (fun x w => strand y w x) :=
  depart_congr_length a l fun x w hw => by rw [strand,hw]

theorem closed_eq (y : I) (l : B) :
    closed y l = if l = [] then 1 else
      depart y l (fun x w => strand y w x) / degree y l := by
  rw [closed,revealAux]
  dsimp only
  rw [depart_strand]

@[simp] theorem closed_nil (y : I) : closed y [] = 1 := by
  rw [closed_eq,ite_eq_left rfl]

theorem closed_zero {y : I} {l : B} (hn : l ≠ []) (hd : degreeNat y l = 0) :
    closed y l = 0 := by
  rw [closed_eq,ite_eq_right hn,degree_eq_zero hd,div_zero]

theorem closed_step (y : I) (l : B) :
    degree y l * closed y l = depart y l (fun x w => strand y w x) := by
  by_cases h : degree y l = 0
  · rw [h,zero_mul,depart_empty (degreeNat_eq_zero h)]
  have hn : l ≠ [] := fun he => h (by rw [he,degree])
  rw [closed_eq,ite_eq_right hn,mul_div_cancel₀ _ h]

theorem strand_step (y : I) (l : B) (a : I) :
    strand y l a = leg a y * closed y l +
      2⁻¹ * depart a l (fun x w => strand y w x) := by
  rw [strand,revealAux,closed_eq]
  dsimp only
  rw [depart_strand,depart_strand]

private theorem reveal_nonneg (y : I) (l : B) :
    0 ≤ closed y l ∧ ∀ a, 0 ≤ strand y l a := by
  induction l using (measure (fun w : B => w.length)).wf.induction with
  | h l ih =>
    have hd (a : I) : 0 ≤ depart a l (fun x w => strand y w x) := by
      rw [← depart_zero a l]
      exact depart_mono _ _ fun x w hw => (ih w hw).2 x
    have hc : 0 ≤ closed y l := by
      rw [closed_eq]
      split
      · exact zero_le_one
      · exact div_nonneg (hd _) (degree_nonneg _ _)
    refine ⟨hc,fun a => ?_⟩
    rw [strand_step]
    exact add_nonneg (mul_nonneg (leg_nonneg _ _) hc) (mul_nonneg (by norm_num) (hd _))

theorem closed_nonneg (y : I) (l : B) : 0 ≤ closed y l := (reveal_nonneg y l).1

variable [Fintype I]

/-- The exposed weight uses its own local factorials. The remaining ratio
is therefore precisely the beta moment `factor`. -/
def disc (y : I) (d : B) : ℝ := closed y d / slots d []

theorem disc_nonneg (y : I) (d : B) : 0 ≤ disc y d :=
  div_nonneg (closed_nonneg y d) (slots_positive _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop
end
