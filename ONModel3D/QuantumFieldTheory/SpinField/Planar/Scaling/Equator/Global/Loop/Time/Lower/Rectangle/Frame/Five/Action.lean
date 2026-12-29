module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates.Algebra

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory UniqueCFT.Geometry.Wedge
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

variable {C X H E : Type*} [MeasurableSpace C] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Chart (Fin 5) C X} {Ω : H} {j : E →ₗᵢ[ℂ] H}

/-- A factorization into the five one-hole phases gives a conjugation preserving
commutation with the second algebra. -/
theorem five_action (e : Coordinates q Ω j) {u : Motion H} {A B : VonNeumannAlgebra H}
    (hAB : A ≤ B.commutant)
    (hA : ∀ i : Fin 5, i ≠ 0 → ∀ s hs, e.U.conjStarAlgEquiv (q.side i s hs) ∈ A.commutant)
    (hB : ∀ s hs, e.U.conjStarAlgEquiv (q.side 0 s hs) ∈ B.commutant)
    (g : Fin 5 → C × X → Circle) (hg : ∀ i, Measurable (g i))
    {F : C × (Fin 5 → X) → Circle} (hF : Measurable F) (hu : u = rotate e.U F hF)
    (h : ∀ᵐ z ∂q.law, F z = g 0 (z.1, z.2 0) * g 1 (z.1, z.2 1) *
      g 2 (z.1, z.2 2) * g 3 (z.1, z.2 3) * g 4 (z.1, z.2 4)) :
    conjugate u A ≤ B.commutant := by
  let phase (i : Fin 5) (z : C × (Fin 5 → X)) := g i (z.1, z.2 i)
  have hphase (i : Fin 5) : Measurable (phase i) :=
    (hg i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let r (i : Fin 5) := rotate e.U (phase i) (hphase i)
  have hside (i : Fin 5) (D : VonNeumannAlgebra H)
      (hcut : ∀ s hs, e.U.conjStarAlgEquiv (q.side i s hs) ∈ D) :
      (r i).toLinearIsometry.toContinuousLinearMap ∈ D := by
    dsimp only [r]
    rw [rotate_conj]
    exact e.localized D i hcut (fun z => (g i z : ℂ)) (Circle.measurable_coe.comp (hg i))
      ⟨1, fun _ => by simp⟩
  let w : Motion H := r 1 * r 2 * r 3 * r 4
  have he : u = r 0 * w := by
    rw [hu]
    simp only [w, r, ← rotate_mul]
    apply rotate_congr
    filter_upwards [h] with z hz
    simpa only [phase, mul_assoc] using hz
  have hmem (i : Fin 5) (hi : i ≠ 0) :
      (r i).toLinearIsometry.toContinuousLinearMap ∈ A.commutant :=
    hside i A.commutant (hA i hi)
  have hw : w.toLinearIsometry.toContinuousLinearMap ∈ A.commutant := by
    let t (i : Fin 5) := (r i).toLinearIsometry.toContinuousLinearMap
    change t 1 * t 2 * t 3 * t 4 ∈ A.commutant
    exact mul_mem (mul_mem (mul_mem (hmem 1 (by decide)) (hmem 2 (by decide)))
      (hmem 3 (by decide))) (hmem 4 (by decide))
  exact localized he hAB (hside 0 B.commutant hB) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
