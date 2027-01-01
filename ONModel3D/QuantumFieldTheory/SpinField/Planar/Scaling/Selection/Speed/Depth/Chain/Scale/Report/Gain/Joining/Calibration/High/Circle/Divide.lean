module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Shift
import Mathlib.Tactic.Abel

/-! Division by a shift factor away from all the roots. No choice
of eigenvectors and no division by differences of repeated roots
of the annihilating polynomial is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_zero kill_sub kill_smul kill_map)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem diff_sub (a : ℝ) (x y : ℕ → E) : diff a (x-y) = diff a x - diff a y :=
  kill_sub [a] x y

theorem diff_smul (a c : ℝ) (x : ℕ → E) : diff a (c • x) = c • diff a x :=
  kill_smul [a] c x

theorem subtract_diff (a b : ℝ) (x : ℕ → E) :
    diff a x - diff b x = (b-a) • x := by
  funext n
  simp only [Pi.sub_apply,Pi.smul_apply,diff,sub_smul]
  abel

theorem solve_shift {l : List ℝ} {a : ℝ} {x : ℕ → E}
    (ha : ∀ b ∈ l, b ≠ a) (hx : kill l x = 0) :
    ∃ v : ℕ → E, diff a v = x ∧ kill l v = 0 := by
  induction l generalizing x with
  | nil =>
    change x = 0 at hx
    subst x
    exact ⟨0,kill_zero [a],rfl⟩
  | cons b l ih =>
    obtain ⟨u,hu,hk⟩ := ih (fun c hc => ha c (List.mem_cons_of_mem _ hc))
      (x := diff b x) hx
    have h : b-a ≠ 0 := sub_ne_zero.mpr (ha b List.mem_cons_self)
    refine ⟨(b-a)⁻¹ • (x-u),?_,?_⟩
    · rw [diff_smul,diff_sub,hu,subtract_diff,inv_smul_smul₀ h]
    · rw [kill,diff_smul,diff_sub,← hu,subtract_diff,inv_smul_smul₀ h]
      exact hk


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
