module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Local

/-! The one-sided physical cuts generate all bounded multipliers in
the conditional chart. This also gives the localized one-side version. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory

variable {I C X : Type*} [Fintype I] [MeasurableSpace C] [MeasurableSpace X]
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : Chart I C X} {Ω : H} {j : E →ₗᵢ[ℂ] H}

namespace Coordinates

variable [CompleteSpace H] (e : Coordinates q Ω j) (D : VonNeumannAlgebra H)

private theorem holds {F : q.space →L[ℂ] q.space}
    (h : ∀ T : q.space →L[ℂ] q.space, e.U.conjStarAlgEquiv T ∈ D.commutant → Commute T F) :
    e.U.conjStarAlgEquiv F ∈ D := by
  rw [← VonNeumannAlgebra.commutant_commutant D, VonNeumannAlgebra.mem_commutant_iff]
  intro W hw
  obtain ⟨T, rfl⟩ := e.U.conjStarAlgEquiv.surjective W
  exact ((h T hw).map e.U.conjStarAlgEquiv).eq

private theorem commutes {T F : q.space →L[ℂ] q.space}
    (h : e.U.conjStarAlgEquiv T ∈ D.commutant) (hf : e.U.conjStarAlgEquiv F ∈ D) :
    Commute T F := by
  have hh : Commute (e.U.conjStarAlgEquiv F) (e.U.conjStarAlgEquiv T) :=
    VonNeumannAlgebra.mem_commutant_iff.mp h _ hf
  have ht := hh.symm.map e.U.conjStarAlgEquiv.symm
  rwa [StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply] at ht

theorem in_of_sides [Nonempty I]
    (h : ∀ i s hs, e.U.conjStarAlgEquiv (q.side i s hs) ∈ D) : e.In D := by
  intro f hf hb
  refine e.holds D fun T ht => commute_multiplier q.law T ?_ f hf hb
  exact q.commute_all T fun i s hs => e.commutes D ht (h i s hs)

theorem localized (i : I) (h : ∀ s hs, e.U.conjStarAlgEquiv (q.side i s hs) ∈ D)
    (f : C × X → ℂ) (hf : Measurable f) (hb : ∃ K : ℝ, ∀ z, ‖f z‖ ≤ K) :
    e.U.conjStarAlgEquiv (multiplier q.law (fun z => f (z.1, z.2 i))
      (hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
      (by obtain ⟨K,hK⟩ := hb; exact ⟨K, fun z => hK (z.1,z.2 i)⟩)) ∈ D := by
  let π : C × (I → X) → C × X := fun z => (z.1, z.2 i)
  have hπ : Measurable π := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine e.holds D fun T ht => commute_local q.law π hπ T ?_ f hf hb
  exact fun s hs => e.commutes D ht (h s hs)

end Coordinates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
