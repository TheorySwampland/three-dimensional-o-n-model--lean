module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law

/-! Similarities and inversion preserve the finite-dimensional laws of
one vector field. Only the inversion clause needs a restriction at the pole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector

open Critical Critical.Interaction Collision FirstZero MeasureTheory QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn}
  {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

theorem conformal_law (h : Input ν S z μ Δ) (hK : Conformal K Δ)
    (hM : ∀ k l (u : Fin k → RealTest), (∀ i, HasCompactSupport ⇑(u i)) →
      Ball.RealWord μ l u = Ball.integrate (K k l) u)
    (n : ℕ) (f : Fin n → SpinTest 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      ∃ g : Fin n → SpinTest 2,
        μ.toMeasure.map (fun ω i => ω (f i)) = μ.toMeasure.map (fun ω i => ω (g i)) ∧
        ∀ i x, g i (r • Q.mulVec x + b) = r ^ (Δ - 3) • f i x) ∧
    ((∀ i, 0 ∉ tsupport ⇑(f i)) →
      ∃ g : Fin n → SpinTest 2,
        μ.toMeasure.map (fun ω i => ω (f i)) = μ.toMeasure.map (fun ω i => ω (g i)) ∧
        ∀ i, g i 0 = 0 ∧ ∀ x : Point 2, x ≠ 0 →
          g i x = radius x ^ (2 * Δ - 6) • f i ((radius x ^ 2)⁻¹ • x)) := by
  refine ⟨?_, inversion (Ball.regular h) hK hM f hf⟩
  intro Q b r hQ hr
  obtain ⟨g, hg, he⟩ := Similarity.exists_test h Q b r hQ hr f
  exact ⟨g, he, hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector
