module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Joint

/-! Transport the measured reference of each individual leg under the same coordinate change as the numerator. Its real reference and its square-root branch are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset PowerSeries WordJet Reference
open scoped Classical

variable {X A I : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {R : FormalMultilinearSeries ℝ X X}
    {U V : ℤ → Reference.Expansion ℕ A X} {s j : ℕ} {S : Finset Site}

theorem subtract {f g : X → Direction} (hR : R 0 = 0)
    (hf : Arm.Graded f) (hg : Arm.Graded g) (x : X) :
    replace R (fun z => f z - g z) x = replace R f x - replace R g x := by
  rw [eq_sub_iff_add_eq,← replace_add hR (hf.sub hg) hg]
  simp only [sub_add_cancel]

theorem units {f : X → Direction} (hR : R 0 = 0) (hf : Arm.Graded f) (x : X) :
    replace R (reciprocal f) x = reciprocal (replace R f) x := by
  have hu : Profile.base (replace R f) = Profile.base f := by
    rw [Profile.base,replace_path,Profile.path_mass hf]
    rfl
  have he : replace R (Profile.unitSeries f) x = Profile.unitSeries (replace R f) x := by
    unfold Profile.unitSeries
    rw [hu]
    by_cases h : Profile.base f = 0
    · simp only [ite_eq_left h,replace_path,Profile.path_one (line_zero hR x)]
    simp only [ite_eq_right h]
    rw [replace_mul hR (Arm.Graded.constant _) hf,replace_constant hR]
  have h₁ := Profile.unit_graded hf
  have h₂ := Profile.unit_zero hf
  have h₃ := (h₁.root h₂).inv
  unfold reciprocal
  rw [hu,replace_mul hR (Arm.Graded.constant _) h₃,replace_constant hR,← he]
  congr 1
  rw [replace_path,Profile.path_inv (line_zero hR x) (h₁.root h₂),
    Profile.path_root (line_zero hR x) h₁ h₂,replace_path]

def Same (R : FormalMultilinearSeries ℝ X X) (U V : ℤ → Reference.Expansion ℕ A X)
    (s j : ℕ) : Prop :=
  ∀ S a, U (-(j:ℤ)) S a s = (V (-(j:ℤ)) S a s).comp R

theorem Same.test (h : Same R U V s j) (hR : R 0 = 0) (f : (↥S → A) → ℝ) :
    replace R (Profile.test V s (-(j:ℤ)) f) = Profile.test U s (-(j:ℤ)) f := by
  funext x
  unfold Profile.test
  rw [replace_sum hR (fun a _ => (Arm.Graded.constant (f a)).mul
    (Profile.ray_graded (V (-(j:ℤ)) S a s)))]
  refine sum_congr rfl fun a _ => ?_
  rw [replace_mul hR (Arm.Graded.constant _) (Profile.ray_graded _),
    replace_constant hR,replace_ray hR,h S a]

theorem Same.normalize (h : Same R U V s j) (hR : R 0 = 0)
    (m : Fin 2 → A → ℝ) (w : List Signal.Mark) (x : X) :
    replace R (Lag.normalize m V s j w) x = Lag.normalize m U s j w x := by
  unfold Lag.normalize
  let f := fun i : Survey.Index w => Profile.test V s (-(j:ℤ)) (pairTest m (w.get i).2.1)
  have hf (i : Survey.Index w) : Arm.Graded (f i) := Profile.test_graded _ _ _ _
  rw [replace_path,Profile.path_prod (line_zero hR x)
    (u := fun i => reciprocal (f i)) (fun i _ => reciprocal_graded (hf i))]
  refine prod_congr rfl fun i _ => ?_
  rw [← replace_path,units hR (hf i)]
  unfold f
  rw [h.test hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
