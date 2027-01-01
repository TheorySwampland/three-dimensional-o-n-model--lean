module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Baseline

/-! Restriction of the whole formal response to any smaller cylinder agrees with its direct reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset WordJet PowerSeries Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open Selection.Layer.Word (Approach Transform)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ}

def Consistent (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) :=
  ∀ {S T : Finset Site} (h : S ⊆ T) (f : (↥S → A) → ℝ),
    Profile.test U s n f = Profile.test U s n (f ∘ Reading.project h)

theorem consistent (B : Reading.Tests A E) (t : Base ℕ V (E →L[ℝ] ℝ))
    (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ))))
    (s : ℕ) (n : ℤ) : Consistent (B.cylinders.words t r) s n := by
  intro S T h f
  funext x
  ext k
  simp only [Profile.test,map_sum,coeff_C_mul,Profile.ray,coeff_mk,Function.comp_apply]
  symm
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := Reading.project (A := A) h)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  let d := Meet.Detection.signal t r n s k (fun _ => x)
  change _ = f i * d (B.word S i)
  rw [B.split S T h,map_sum,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [(mem_filter.mp hy).2]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
