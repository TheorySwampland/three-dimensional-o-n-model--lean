module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Insert

/-! Reindexing a table commutes with every single-mark update. The
comparison of marks is relative to the active table, so a change of
labels need not preserve the numerical value of a mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Update

variable {Ω I K : Type*} [DecidableEq K] {U : Update Ω I K}
  {ω ω' : Ω} {u : Site}

/-- Translate a realization before taking any differences. -/
def Covariant (U : Update Ω I K) (u : Site) (ω ω' : Ω) : Prop :=
  ∃ (f : I ≃ I) (g : K ≃ K),
    U.roots ω' (-u) = (U.roots ω 0).map f.toEmbedding ∧
    U.marks ω' 0 = (U.marks ω u).map g.toEmbedding ∧
    ∀ i ∈ U.roots ω 0,
      U.active ω' (f i) = (U.active ω i).map g.toEmbedding ∧
      (∀ j ∈ U.active ω i, ∀ k ∈ U.active ω i,
        U.rank ω' (g j) < U.rank ω' (g k) ↔ U.rank ω j < U.rank ω k) ∧
      ∀ S ⊆ U.active ω i, ∀ σ, U.read ω i S σ =
        U.read ω' (f i) (S.map g.toEmbedding) (moveSpin u σ)

theorem Covariant.reindexes (h : U.Covariant u ω ω') :
    U.stage.Reindexes u ω ω' := by
  obtain ⟨f,g,hf,hg,hact⟩ := h
  refine ⟨f,g,hf,hg,?_⟩
  intro i hi k _ σ
  obtain ⟨ha,hr,he⟩ := hact i hi
  have hm : g k ∈ U.active ω' (f i) ↔ k ∈ U.active ω i := by
    rw [ha]
    exact Finset.mem_map' _
  simp only [stage, hm]
  by_cases hk : k ∈ U.active ω i
  · have hp : earlier (U.active ω' (f i)) (U.rank ω') (g k) =
        (earlier (U.active ω i) (U.rank ω) k).map g.toEmbedding := by
      rw [earlier,earlier,ha,Finset.filter_map]
      exact congrArg _ (Finset.filter_congr fun j hj => hr j hj k hk)
    have hs : earlier (U.active ω i) (U.rank ω) k ⊆ U.active ω i := Finset.filter_subset _ _
    simp only [ite_eq_left hk, increment, Pi.sub_apply]
    rw [he _ (Finset.insert_subset_iff.mpr ⟨hk,hs⟩), he _ hs, hp, Finset.map_insert]
    rfl
  · simp [hk]

theorem stationary {r : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
    (h : ∀ u ∈ box r, ∃ θ : Ω → Ω, MeasurePreserving θ μ μ ∧
      ∀ᵐ ω ∂μ, U.Covariant u ω (θ ω)) : U.stage.Stationary μ r := by
  intro u hu
  obtain ⟨θ,hθ,he⟩ := h u hu
  exact ⟨θ,hθ,he.mono fun _ hw => hw.reindexes⟩

end Update

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
