module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Separated.Quotient

/-! Finite dimensionality and nilpotence descend from the full stationary quotient to the part seen by Taylor arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open MvPowerSeries
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue_nil)
open Letter.Period.Separated (residue project_surjective residue_project)


variable {ι : Type} (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

theorem finite [Fintype ι] : FiniteDimensional ℝ (Separated.Quotient Z M) := by
  let _ := Letter.Scalar.finite_ring Z M
  exact Module.Finite.of_surjective (Separated.project Z M).toLinearMap (project_surjective _ _)

private theorem nil_map {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (ρ : R →ₐ[ℝ] ℝ) (σ : S →ₐ[ℝ] ℝ) (φ : R →ₐ[ℝ] S) (hp : Function.Surjective φ)
    (he : ∀ x, σ (φ x) = ρ x) {n : ℕ} (hn : (RingHom.ker ρ.toRingHom)^n = ⊥) :
    (RingHom.ker σ.toRingHom)^n = ⊥ := by
  have h : RingHom.ker σ.toRingHom = Ideal.map φ.toRingHom (RingHom.ker ρ.toRingHom) := by
    refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
    · obtain ⟨u,rfl⟩ := hp x
      change σ (φ u) = 0 at hx
      exact Ideal.mem_map_of_mem φ.toRingHom (show u ∈ RingHom.ker ρ.toRingHom from
        (he u).symm.trans hx)
    intro x hx
    change ρ x = 0 at hx
    exact (he x).trans hx
  rw [h,← Ideal.map_pow,hn,Ideal.map_bot]

set_option maxHeartbeats 700000 in
theorem nil (hz : ∀ i, constantCoeff (Z i) = 0) :
    (RingHom.ker (residue (M := M) hz).toRingHom)^(M+1) = ⊥ := by
  have ht := nil_map (R := UniqueCFT.Rigidity.Arc.QuotientRing ι Z M) (S := Separated.Quotient Z M)
    (UniqueCFT.Rigidity.Arc.QuotientRing.residue Z M hz)
    (residue (M := M) hz) (Separated.project Z M) (project_surjective Z M)
    (residue_project (M := M) hz) (residue_nil Z M hz)
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
