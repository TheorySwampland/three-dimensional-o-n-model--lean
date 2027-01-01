module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Read.Finish
import Mathlib.Tactic.Linarith

/-! Final real estimates for perturbing along one remote test and
for changing either endpoint on the summable exterior region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)

variable {ν : Construction.Mesh.Grid.Law}

theorem charged_tail (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K₀ ≥ (1:ℝ), ∀ {A : ℝ} {g : Primitive.Control}, K₀ ≤ A →
      ∀ S : Shell ν A g, S.σ ≤ 1/8 → ChargedTail S := by
  obtain ⟨K,hK⟩ := Optics.constants hν
  exact ⟨Chart.plain K+1,by linarith only [Chart.plain_pos hK.price.1],
    fun hA S _ => Field.charged hν hK hA S⟩

theorem tail_moment (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K₀ ≥ (1:ℝ), ∀ {A : ℝ} {g : Primitive.Control}, K₀ ≤ A →
      ∀ S : Shell ν A g, S.σ ≤ 1/8 → TailMoment S := by
  obtain ⟨K,hK,h⟩ := charged_tail hν
  exact ⟨K,hK,fun hA S hs => (h hA S hs).tail⟩

theorem outer_moment (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K₀ ≥ (1:ℝ), ∀ {A : ℝ} {g : Primitive.Control}, K₀ ≤ A →
      ∀ S : Shell ν A g, S.σ ≤ 1/8 → OuterMoment S := by
  obtain ⟨K,hK⟩ := Optics.constants hν
  exact ⟨Chart.plain K+1,by linarith only [Chart.plain_pos hK.price.1],
    fun hA S _ => Field.outer_moment hν hK hA S⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
