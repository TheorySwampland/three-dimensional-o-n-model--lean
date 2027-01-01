module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Border
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Interior

/-! An interior scalar prediction is tested weakly against any bounded function outside the hole. Only the true density pays a discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Critical Reference
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window window_iff)
open Carrier (inside splice discrepancy border)
open Meet.Reading (project)
open Meet.Mixing (mean)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {V W S : Finset Site}

variable [Nonempty A]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bounded_factor {F : LettersOn A V → ℝ} (h : W ⊆ V) (hF : Local W F)
    (hf : ∀ x, |F x| ≤ 1) :
    ∃ f : LettersOn A W → ℝ, (∀ y, |f y| ≤ 1) ∧ F = f ∘ project h := by
  refine ⟨fun y => F (fun i => Chain.Scale.Report.Gain.Trace.fill y i.val),
    fun _ => hf _,funext fun x => hF x _ (fun i hi => ?_)⟩
  exact (Chain.Scale.Report.Gain.Trace.fill_apply (project h x) hi).symm

theorem weak_splice (h : W ⊆ V) (hs : S ⊆ W) (hp : Strict p)
    {F : LettersOn A V → ℝ} (hF : Local W F) (hf : ∀ x, |F x| ≤ 1) :
    ∃ r : LettersOn A (W \ S) → ℝ, (∀ y, |r y| ≤ 1) ∧
      ∀ G : LettersOn A V → ℝ, Local (V \ S) G → (∀ x, |G x| ≤ 1) →
        |mean p V (fun x => F x * G x) -
          mean p V (fun x => r (project sdiff_subset (project h x)) * G x)| ≤
            discrepancy p h S := by
  obtain ⟨f,hf',rfl⟩ := bounded_factor h hF hf
  refine ⟨border p W S f,border_bound hp hf',fun G hG hg => ?_⟩
  obtain ⟨g,rfl⟩ := hG.factor sdiff_subset
  simp only [Function.comp_apply]
  rw [← splice_mean h hs p f g,mean,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg x)).trans (hf x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
