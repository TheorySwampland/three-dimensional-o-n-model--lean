module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Private

/-! Postprocessing an observed record requires neither a new layer nor a larger observation budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m b c n : ℕ} {K : Channel (width m) A} {S T : Finset Site}

omit [Fintype A] in
theorem privateLaw.post {f : (↥S → A) → I → ℝ} (hf : privateLaw f)
    {g : I → J → ℝ} (hp : ∀ i j, 0 ≤ g i j) (hu : ∀ i, ∑ j, g i j = 1) :
    privateLaw (S := S) (fun x j => ∑ i, f x i * g i j) := by
  refine ⟨fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hf.1 ..) (hp ..),fun x => ?_⟩
  rw [sum_comm]
  simp only [← mul_sum,hu,mul_one,hf.2]

theorem Sensed.post {F : (↥S → A) → I → ℝ} (h : Sensed K b n F)
    {g : I → J → ℝ} (hp : ∀ i j, 0 ≤ g i j) (hu : ∀ i, ∑ j, g i j = 1) :
    Sensed K b n (S := S) (fun x j => ∑ i, F x i * g i j) := by
  cases n with
  | zero =>
    rw [Sensed] at h ⊢
    obtain ⟨U,u,hb,f,hf,rfl⟩ := h
    exact ⟨U,u,hb,_,hf.post hp hu,rfl⟩
  | succ n =>
    rw [Sensed] at h ⊢
    obtain ⟨U,u,hb,R,r,X,hX,P,hP,f,hf,rfl⟩ := h
    refine ⟨U,u,hb,R,r,X,hX,P,hP,fun z y j => ∑ i, f z y i * g i j,
      fun z => (hf z).post hp hu,?_⟩
    funext x j
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum,sum_comm]
    simp only [← mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
