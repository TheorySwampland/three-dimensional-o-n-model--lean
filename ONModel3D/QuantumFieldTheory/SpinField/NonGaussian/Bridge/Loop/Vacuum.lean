module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Reveal

/-! The exposed cycles and an arbitrary residual vacuum off the tested
site give every vacuum pairing exactly once. The simultaneous second
identity keeps the part of the cycle that is still open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop

open Bridge.Orientation

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "B" => List (I × I)

def residual (y : I) (r : B) : ℝ := if degreeNat y r = 0 then vac r else 0

theorem residual_nonneg (y : I) (r : B) : 0 ≤ residual y r :=
  ite_nonneg (vac_nonneg _) le_rfl

private theorem vac_split_zero {y : I} {l : B} (h : degreeNat y l = 0) :
    vac l = split l (fun d r => residual y r * closed y d) := by
  let f : B → B → ℝ := fun d r => if d = [] then residual y r else 0
  have hf : split l f = f [] l :=
    split_left_empty l fun _ _ hn => ite_eq_right hn
  have he : split l f = vac l := by
    rw [hf]
    simp [f,residual,h]
  refine he.symm.trans (split_congr l fun d r hd => ?_)
  by_cases hn : d = []
  · simp [f,hn]
  · have hd' := hd.degree y
    have hz : degreeNat y d = 0 := by omega
    simp [f,hn,closed_zero hn hz]

private theorem vac_split_aux (y : I) (l : B) :
    vac l = split l (fun d r => residual y r * closed y d) ∧
      ∀ a, marked l a y (fun _ => 1) =
        split l (fun d r => residual y r * strand y d a) := by
  induction l using (measure (fun w : B => w.length)).wf.induction with
  | h l ih =>
    have hm (a : I) :
        depart a l (fun x w => marked w x y (fun _ => 1)) =
          split l (fun d r => depart a d (fun x w => residual y r * strand y w x)) := by
      refine Eq.trans ?_ (depart_split_left a l (fun x w r => residual y r * strand y w x))
      exact depart_congr a l fun x w hw => (ih w hw).2 x
    have hv : vac l = split l (fun d r => residual y r * closed y d) := by
      by_cases h : degree y l = 0
      · exact vac_split_zero (degreeNat_eq_zero h)
      apply mul_left_cancel₀ h
      rw [vac_step,hm,← split_mul]
      refine split_congr l fun d r hd => ?_
      rw [depart_mul,← closed_step]
      by_cases hr : degreeNat y r = 0
      · have he : degree y l = degree y d := by
          rw [← degreeNat_cast,hd.degree,hr,Nat.add_zero,degreeNat_cast]
        rw [he,mul_left_comm]
      · rw [residual,ite_eq_right hr,zero_mul,zero_mul,mul_zero]
    refine ⟨hv,fun a => ?_⟩
    rw [marked_step,hv,mul_one,hm,← split_mul,← split_mul,← split_add]
    refine split_congr l fun d r _ => ?_
    rw [strand_step,depart_mul]
    ring

theorem vac_split (y : I) (l : B) :
    vac l = split l (fun d r => closed y d * residual y r) := by
  refine (vac_split_aux y l).1.trans ?_
  exact split_congr l fun _ _ _ => mul_comm _ _

theorem closed_le_vac (y : I) (l : B) : closed y l ≤ vac l := by
  have h := split_left_le l (f := fun d r => closed y d * residual y r)
    (fun d r => mul_nonneg (closed_nonneg y d) (residual_nonneg y r))
  rw [← vac_split] at h
  simpa [residual,degreeNat,vac_nil] using h

theorem disc_le_orient (y : I) (l : B) : disc y l ≤ orient l 1 := by
  rw [disc,div_le_iff₀ (slots_positive _ _),mul_comm]
  exact closed_le_vac y l

theorem disc_support (y : I) (d : B) (h : disc y d ≠ 0) : orient d 1 ≠ 0 :=
  ((lt_of_le_of_ne (disc_nonneg y d) (Ne.symm h)).trans_le (disc_le_orient y d)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop
end
