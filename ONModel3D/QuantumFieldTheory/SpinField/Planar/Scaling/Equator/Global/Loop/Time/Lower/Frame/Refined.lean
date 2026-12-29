module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Five.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement.Cuts

/-! Locality of the intrinsic four-slot action in a five-hole refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory ProbabilityTheory Filter
open Recovery.Plane.Arm.Product (Chart Refinement joint)
open scoped Classical

variable {C X A Y : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace Y] [StandardBorelSpace X]
    {q : Chart (Fin 4) C X} {p : Chart (Fin 5) A Y}

variable (r : Refinement q p parts) {f : C → Phase}
    [StandardBorelSpace Y] [Nonempty Y]
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Ω : H} {j : E →ₗᵢ[ℂ] H}
    (e : Recovery.Plane.Arm.Product.Coordinates q Ω j)
    (e' : Recovery.Plane.Arm.Product.Coordinates p Ω j)

open UniqueCFT.Geometry.Wedge (conjugate)

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem act_refined (ha : r.toRecords.Agrees e e') (hf : Admissible q f) :
    act e hf = rotate e'.U (weight q f ∘ r.map)
      ((measurable_weight q hf.measurable).comp r.measurable_map) := by
  have hmap : (act e hf).toLinearIsometry.toContinuousLinearMap =
      (rotate e'.U (weight q f ∘ r.map)
        ((measurable_weight q hf.measurable).comp r.measurable_map)).toLinearIsometry.toContinuousLinearMap := by
    rw [act,rotate_conj,rotate_conj]
    exact ha _ _ _
  exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun hmap x

/-- The action of a balanced phase in the old four-hole frame preserves
commutation of the two separated inner algebras. -/
theorem refined_locality {M N : VonNeumannAlgebra H}
    (h : Sections q) (ha : r.toRecords.Agrees e e') (high : Bool)
    (hs : p.Slices (splitPair high)) (hMN : M ≤ N.commutant)
    (hM : ∀ i : Fin 5, i ≠ 0 → ∀ s hs, e'.U.conjStarAlgEquiv (p.side i s hs) ∈ M.commutant)
    (hN : ∀ s hs, e'.U.conjStarAlgEquiv (p.side 0 s hs) ∈ N.commutant)
    (hf : Admissible q f) : conjugate (act e hf) M ≤ N.commutant := by
  obtain ⟨g,hg,he⟩ := factored r h high hs hf
  exact five_action e' hMN hM hN g hg _ (act_refined r e e' ha hf) he

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
