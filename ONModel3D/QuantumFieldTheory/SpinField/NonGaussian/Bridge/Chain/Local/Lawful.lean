module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Total

/-! The limit readings satisfy the laws of the abstract field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b ψ : Point 2 → ℝ} {x y z h : Point 2}

section Outside

theorem field_A_off (hx : ¬‖x‖ < t) : (limitField ν U v t).A b x = 0 := by
  dsimp only [limitField]
  exact indicator_of_notMem (s := {x : Point 2 | ‖x‖ < t}) hx _

theorem field_J_off (hx : ¬‖x‖ < t) : (limitField ν U v t).J a b x = 0 := by
  dsimp only [limitField]
  exact indicator_of_notMem (s := {x : Point 2 | ‖x‖ < t}) hx _

theorem field_w_off (hx : ¬(‖x‖ < t ∧ ‖y‖ < t ∧ x ≠ y)) : (limitField ν U v t).w b x y = 0 := by
  dsimp only [limitField]
  exact indicator_of_notMem (s := {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2}) (a := (x,y)) hx _

theorem field_n_off (hx : ¬(‖x‖ < t ∧ ‖y‖ < t ∧ x ≠ y)) : (limitField ν U v t).n a b x y = 0 := by
  dsimp only [limitField]
  exact indicator_of_notMem (s := {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2}) (a := (x,y)) hx _

theorem field_s_off (hx : ¬(‖x‖ < t ∧ ‖y‖ < t ∧ ‖z‖ < t ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z)) :
    (limitField ν U v t).s a b x y z = 0 := by
  dsimp only [limitField]
  exact indicator_of_notMem (s := {p : Point 2 × Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧
    p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}) (a := (x,y,z)) hx _

end Outside

theorem two_injective (h : x ≠ y) : Function.Injective ![x,y] := fun i j hij => by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij h.symm
  · rfl

variable (W : World ν η U v)
include W

theorem lawful_A (x : Point 2) : Linear t fun b => (limitField ν U v t).A b x := by
  by_cases hx : ‖x‖ < t
  · simp only [field_A hx]
    exact ⟨fun b hb => (good_leg W hb).nonneg W.joint (fun _ => hb.nonneg) (spots_one hx),
      fun a b ha hb => gaze_one_add ((good_leg W ha).integrable _ (spots_one hx)) ((good_leg W hb).integrable _ (spots_one hx)),
      fun c _ b _ => gaze_one_smul c⟩
  · simp only [field_A_off hx]
    exact ⟨fun _ _ => le_rfl,fun _ _ _ _ => (add_zero _).symm,fun c _ _ _ => (mul_zero c).symm⟩

theorem lawful_J (x : Point 2) (hb : Leg t b) : Linear t fun a => (limitField ν U v t).J a b x := by
  by_cases hx : ‖x‖ < t
  · simp only [field_J hx]
    refine ⟨fun a ha => div_nonneg ((good_legs W ha hb).nonneg W.joint (fun k => by
        fin_cases k; exacts [ha.nonneg,hb.nonneg]) (spots_one hx)) zero_le_two,
      fun a a' ha ha' => ?_,fun c _ a _ => ?_⟩
    · rw [legs_add W ha ha' hb hx,add_div]
    · rw [legs_smul,mul_div_assoc]
  · simp only [field_J_off hx]
    exact ⟨fun _ _ => le_rfl,fun _ _ _ _ => (add_zero _).symm,fun c _ _ _ => (mul_zero c).symm⟩

theorem lawful_w (x y : Point 2) : Linear t fun b => (limitField ν U v t).w b x y := by
  refine ⟨fun b hb => w_nonneg W hb x y,fun a b ha hb => ?_,fun c _ b _ => ?_⟩ <;>
    by_cases hx : ‖x‖ < t ∧ ‖y‖ < t ∧ x ≠ y
  · rw [field_w hx.1 hx.2.1 hx.2.2,field_w hx.1 hx.2.1 hx.2.2,field_w hx.1 hx.2.1 hx.2.2,
      gaze_one_add ((good_arm W ha).integrable _ (spots_two hx.1 hx.2.1 hx.2.2))
        ((good_arm W hb).integrable _ (spots_two hx.1 hx.2.1 hx.2.2)),add_div]
  · rw [field_w_off hx,field_w_off hx,field_w_off hx,add_zero]
  · rw [field_w hx.1 hx.2.1 hx.2.2,field_w hx.1 hx.2.1 hx.2.2,gaze_one_smul,mul_div_assoc]
  · rw [field_w_off hx,field_w_off hx,mul_zero]

theorem lawful_n (x y : Point 2) (hb : Leg t b) : Linear t fun a => (limitField ν U v t).n a b x y := by
  refine ⟨fun a ha => n_nonneg W ha hb x y,fun a a' ha ha' => ?_,fun c _ a _ => ?_⟩ <;>
    by_cases hx : ‖x‖ < t ∧ ‖y‖ < t ∧ x ≠ y
  · rw [field_n hx.1 hx.2.1 hx.2.2,field_n hx.1 hx.2.1 hx.2.2,field_n hx.1 hx.2.1 hx.2.2,
      cross_add W ha ha' hb hx.1 hx.2.1 hx.2.2,add_div]
  · rw [field_n_off hx,field_n_off hx,field_n_off hx,add_zero]
  · rw [field_n hx.1 hx.2.1 hx.2.2,field_n hx.1 hx.2.1 hx.2.2,cross_smul,mul_div_assoc]
  · rw [field_n_off hx,field_n_off hx,mul_zero]

theorem lawful_s (x y z : Point 2) (hb : Leg t b) : Linear t fun a => (limitField ν U v t).s a b x y z := by
  refine ⟨fun a ha => s_nonneg W ha hb x y z,fun a a' ha ha' => ?_,fun c _ a _ => ?_⟩ <;>
    by_cases hx : ‖x‖ < t ∧ ‖y‖ < t ∧ ‖z‖ < t ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hx
    rw [field_s h₁ h₂ h₃ h₄ h₅ h₆,field_s h₁ h₂ h₃ h₄ h₅ h₆,field_s h₁ h₂ h₃ h₄ h₅ h₆,
      both_add W ha ha' hb h₁ h₂ h₃ h₄ h₅ h₆,add_div]
  · rw [field_s_off hx,field_s_off hx,field_s_off hx,add_zero]
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hx
    rw [field_s h₁ h₂ h₃ h₄ h₅ h₆,field_s h₁ h₂ h₃ h₄ h₅ h₆,both_smul,mul_div_assoc]
  · rw [field_s_off hx,field_s_off hx,mul_zero]

omit W in
theorem symmetric_J (a b : Point 2 → ℝ) (x : Point 2) : (limitField ν U v t).J a b x = (limitField ν U v t).J b a x := by
  by_cases hx : ‖x‖ < t
  · rw [field_J hx,field_J hx,legs_comm]
  · rw [field_J_off hx,field_J_off hx]

theorem symmetric_n (a b : Point 2 → ℝ) (x y : Point 2) :
    (limitField ν U v t).n a b x y = (limitField ν U v t).n b a y x := by
  by_cases hx : ‖x‖ < t ∧ ‖y‖ < t ∧ x ≠ y
  · rw [field_n hx.1 hx.2.1 hx.2.2,field_n hx.2.1 hx.1 hx.2.2.symm,cross_comm W.joint]
  · rw [field_n_off hx,field_n_off fun h => hx ⟨h.2.1,h.1,h.2.2.symm⟩]

omit W in
theorem symmetric_s (a b : Point 2 → ℝ) (x y z : Point 2) :
    (limitField ν U v t).s a b x y z = (limitField ν U v t).s b a x z y := by
  by_cases hx : ‖x‖ < t ∧ ‖y‖ < t ∧ ‖z‖ < t ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hx
    rw [field_s h₁ h₂ h₃ h₄ h₅ h₆,field_s h₁ h₃ h₂ h₅ h₄ h₆.symm,both_flip]
  · rw [field_s_off hx,field_s_off fun h => hx ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.symm⟩]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
