module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Group
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Invariant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Translation

/-! Continuous spatial motions commute with the magnetic stabilizer. -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_mul conjugate_inv)

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}

/-- A continuous family of spatial motions preserving the magnetic image and
carrying open local algebras to open local algebras commutes with the stabilizer. -/
theorem Magnetic.parallel (m : Magnetic Ω M j D) (h : Ambient Ω M)
    (T : ℂ → Motion H) (hT : ∀ x : H, Continuous (fun y => T y x)) (h₀ : T 0 = 1)
    (hj : ∀ y x, x ∈ Set.range j → T y x ∈ Set.range j)
    (ht : ∀ y C, IsOpen C → ∃ E : Set ℂ, IsOpen E ∧ conjugate (T y) (M C) = M E)
    (u : stabilizer M j) (y : ℂ) (x : H) : u.val (T y x) = T y (u.val x) := by
  refine translation_commutes (stabilizer M j) (dense_eig _ (m.commutes h) (m.orbit h))
    T hT h₀ ?_ u y x
  intro a v hv
  obtain ⟨hfix, hnet⟩ := mem_stabilizer.mp hv
  apply mem_stabilizer.mpr
  constructor
  · intro z hz
    change (T a).symm (v (T a z)) = z
    rw [hfix _ (hj a z hz), (T a).symm_apply_apply]
  · intro C hC
    obtain ⟨F, hF, he⟩ := ht a C hC
    simp only [conjugate_mul]
    rw [he, hnet F hF, ← he, conjugate_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
