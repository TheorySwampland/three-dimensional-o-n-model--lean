module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Definition

/-! Re-root a plan at the cell of one marked change. The labels of the
root and of the marked point can be relabelled separately. Measure-zero
ties in the allocation of cells are harmless. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Stage

variable {Ω I K : Type*} {A : Stage Ω I K} {ω ω' : Ω} {u : Site}

/-- Correspondence between the labels before and after moving the origin
to the marked cell. Only changes between the two selected cells matter. -/
def Reindexes (A : Stage Ω I K) (u : Site) (ω ω' : Ω) : Prop :=
  ∃ (f : I ≃ I) (g : K ≃ K),
    A.roots ω' (-u) = (A.roots ω 0).map f.toEmbedding ∧
    A.marks ω' 0 = (A.marks ω u).map g.toEmbedding ∧
    ∀ i ∈ A.roots ω 0, ∀ k ∈ A.marks ω u, ∀ σ,
      A.change ω i k σ = A.change ω' (f i) (g k) (moveSpin u σ)

theorem Reindexes.outgoing_eq (h : A.Reindexes u ω ω') (σ : SpinConfiguration 2) :
    A.outgoing ω u σ = A.incoming ω' u (moveSpin u σ) := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  simp only [outgoing, incoming, hf, hg, Finset.sum_apply, Finset.sum_map]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi => he i hi k hk σ

variable [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ}

/-- Stationarity only at the finitely many displacements in use. -/
def Stationary (A : Stage Ω I K) (μ : Measure Ω) (r : ℕ) : Prop :=
  ∀ u ∈ box r, ∃ θ : Ω → Ω, MeasurePreserving θ μ μ ∧ ∀ᵐ ω ∂μ, A.Reindexes u ω (θ ω)

/-- Finiteness at a fixed spin configuration is enough to exchange the
plan integral and the finite sum over displacements. -/
def Finite (A : Stage Ω I K) (μ : Measure Ω) (r : ℕ) : Prop :=
  ∀ u ∈ box r, ∀ σ, Integrable (fun ω => A.incoming ω u σ) μ

theorem outgoing_integral (h : A.Stationary μ r) (hf : A.Finite μ r)
    (hu : u ∈ box r) (σ : SpinConfiguration 2) :
    Integrable (fun ω => A.outgoing ω u σ) μ ∧
      (∫ ω, A.outgoing ω u σ ∂μ) = A.values μ u (moveSpin u σ) := by
  obtain ⟨θ,hθ,he⟩ := h u hu
  let F (ω : Ω) := A.incoming ω u (moveSpin u σ)
  have hF : Integrable F μ := hf u hu _
  have heq : (fun ω => A.outgoing ω u σ) =ᵐ[μ] F ∘ θ :=
    he.mono fun _ hw => hw.outgoing_eq σ
  refine ⟨(hθ.integrable_comp_of_integrable hF).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  have hm : Integrable F (μ.map θ) := by rwa [hθ.map_eq]
  exact (integral_map hθ.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [hθ.map_eq]; rfl)

/-- Double counting first by the old root and then by the marked cell. -/
theorem reroot (h : A.Stationary μ r) (hf : A.Finite μ r) :
    mean μ (fun ω => ∑ u ∈ box r, A.outgoing ω u) = shiftSum r (A.values μ) := by
  funext σ
  simp only [mean, shiftSum, Finset.sum_apply]
  rw [integral_finsetSum _ (fun _ hu => (outgoing_integral h hf hu σ).1)]
  exact Finset.sum_congr rfl fun _ hu => (outgoing_integral h hf hu σ).2

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
