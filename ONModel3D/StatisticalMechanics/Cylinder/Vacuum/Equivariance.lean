module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Rotation

/-! Pullback by a symmetry of the layer law and the transfer kernel
commutes with the continuous transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

variable (u : Layer N L ≃ₜ Layer N L)

def pull (f : Wave N L) : Wave N L := ⟨fun s => f (u s), f.continuous.comp u.continuous⟩

theorem pull_apply (f : Wave N L) (s : Layer N L) : pull u f s = f (u s) := rfl

theorem B_pull (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) (f : Wave N L) :
    B N L β (pull u f) = pull u (B N L β f) := by
  apply ContinuousMap.ext
  intro s
  rw [pull_apply, B_apply, B_apply]
  have h := hu.integral_comp u.measurableEmbedding
    (fun t => (kernel β (u s) t : ℂ) * f t)
  simp only [hk] at h
  exact h

theorem pull_eigen (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t)
    {f : Wave N L} (he : IsEigenfunction β r f) : IsEigenfunction β r (pull u f) := by
  rw [eigen_iff,B_pull u hu hk, eigen_iff.mp he]
  rfl

theorem horizontal_turn (g : GroupO N) (s : Layer N L) :
    horizontal (turn L g s) = horizontal s := by
  simp only [horizontal, turn_apply, LinearIsometryEquiv.inner_map_map]

theorem kernel_turn (β : ℝ) (g : GroupO N) (s t : Layer N L) :
    kernel β (turn L g s) (turn L g t) = kernel β s t := by
  simp only [kernel, horizontal_turn, turn_apply, LinearIsometryEquiv.inner_map_map]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
