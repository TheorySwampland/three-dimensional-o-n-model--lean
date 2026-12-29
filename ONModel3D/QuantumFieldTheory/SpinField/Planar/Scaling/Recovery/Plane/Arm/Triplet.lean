module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Triplet.Moments
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Triplet.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Combine.Products

/-! Rank-one product moments force a finite vector family into one cyclic subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Triplet

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm
open scoped ComplexConjugate ENNReal

variable {H Ω A B I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [Fintype I]
  {D : VonNeumannAlgebra H} {ξ : I → H} {π : Ω → A × B} {μ : Measure Ω} {g : I → Ω → ℂ}

theorem common [IsFiniteMeasure μ] (hπ : Measurable π) (hg : ∀ i, Measurable (g i))
    (hg₂ : ∀ i, MemLp (g i) 2 μ) {L : I → I → A × B → ℂ}
    (hL : ∀ i j, Measurable (L i j))
    (hcross : ∀ i j, L i j ∘ π =ᵐ[μ] fun ω => conj (g i ω) * g j ω)
    (ht : Moments D ξ π μ g) :
    ∃ e, ∀ i, ξ i ∈ Cyclic.space D e := by
  obtain ⟨c,hc⟩ := combine_ratio_products g hg hg₂ hπ L hL hcross
  let e := ∑ j, c j • ξ j
  refine ⟨e,fun i => (Cyclic.mem_space D e (ξ i)).mpr (Metric.mem_closure_iff.mpr ?_)⟩
  intro ε hε
  obtain ⟨n,u,v,hu,hv,ha⟩ := hc i hε
  obtain ⟨R,hR⟩ := ht.test hπ hg₂ c i u v hu hv
  refine ⟨R.val e,⟨R,rfl⟩,?_⟩
  rw [dist_eq_norm,← ENNReal.ofReal_lt_ofReal_iff hε,ofReal_norm]
  exact hR.trans_lt ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Triplet
end
