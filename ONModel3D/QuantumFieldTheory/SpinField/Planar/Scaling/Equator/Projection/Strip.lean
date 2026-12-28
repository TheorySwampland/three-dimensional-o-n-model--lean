module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Flow
public import UniqueCFT.Analysis.Modular.Bisognano.Vector

/-!
# Identification of one-leg motion from the half strip

The upper edge is tested by scalar matrix elements against real windows.
Only a germ of the lower edge has to be identified with the transported
windows. The continuation belongs to the one-leg Hilbert space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Filter
open ConformalFieldTheory.Ward (flow flowAt eventually_support)
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : JointField 2 E (Fin 2)}
    {D U : Set (Point 2)} {Δ : ℝ} {A : Sector J D H}

/-- Scalar upper-edge tests and the geometric real boundary value for
a bounded vector-valued continuation through half the thermal strip. -/
def Continues (A : Sector J D H) (Δ : ℝ) (U : Set (Point 2)) : Prop :=
  ∀ f, Inside U f → ∃ F : ℂ → H,
    DifferentiableOn ℂ F Borchers.interior ∧ ContinuousOn F Borchers.strip ∧
    (∃ C : ℝ, ∀ z ∈ Borchers.strip, ‖F z‖ ≤ C) ∧
    (∀ t : ℝ, F t ∈ closure (windows A.vector D)) ∧
    (∀ (t : ℝ) g, Inside D g → (⟪A.vector g, F (t + Real.pi * Complex.I)⟫_ℂ).im = 0) ∧
    ∀ᶠ t : ℝ in 𝓝 0, ∀ g, Inside D g →
      ⟪A.vector g, F t⟫_ℂ = ⟪A.vector g, A.vector (flow Δ t f)⟫_ℂ

private theorem vector_ext {x y : H} (he : ∀ g, Inside D g →
    ⟪A.vector g, x⟫_ℂ = ⟪A.vector g, y⟫_ℂ) : x = y := by
  have h : innerSL ℂ x = innerSL ℂ y := by
    apply ContinuousLinearMap.ext_on A.cyclic
    rintro _ ⟨g, hg, rfl⟩
    exact (inner_conj_symm _ _).symm.trans
      ((congrArg (starRingEnd ℂ) (he g hg)).trans (inner_conj_symm _ _))
  exact ext_inner_right ℂ fun z => DFunLike.congr_fun h z

private theorem upper_mem {x : H} (he : ∀ g, Inside D g →
    (⟪A.vector g, x⟫_ℂ).im = 0) : x ∈ A.space.toClosedSubmodule.symplComp := by
  refine ClosedSubmodule.mem_symplComp_iff.mpr fun y hy => ?_
  have hy' : y ∈ closure (windows A.vector D) := A.full.symm ▸ hy
  have hc : IsClosed {z : H | (⟪z, x⟫_ℂ).im = 0} := isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hc hy'
  rintro _ ⟨g, hg, rfl⟩
  exact he g hg

variable [CompleteSpace H]

/-- Strip rigidity identifies the modular motion. Compact support after
transport follows from the explicit real spacetime flow. -/
theorem Continues.evolves (h : A.Continues Δ U) (ho : IsOpen D) (hu : U ⊆ D) :
    A.Evolves (flow Δ) (U ∩ Metric.closedBall 0 (1/4)) := by
  intro f hf
  have hs := hf.2.trans Set.inter_subset_left
  have hb := flowAt Δ f hf.1 (hf.2.trans Set.inter_subset_right)
  obtain ⟨F, hd, hc, hn, hl, hh, he⟩ := h f ⟨hf.1, hs⟩
  have hF : Bisognano.Crossing A.space F :=
    ⟨hd, hc, hn, fun t =>
      show F t ∈ (A.space.toClosedSubmodule : Set H) from A.full ▸ hl t,
      fun t => upper_mem (hh t)⟩
  have h₀ : F 0 = A.vector f := by
    have ha := vector_ext (he.self_of_nhds)
    rwa [Complex.ofReal_zero, hb.1] at ha
  obtain ⟨K, hK, hm⟩ := hb.2.2.1
  filter_upwards [he, eventually_support ho (hs.trans hu)] with t ht ht'
  refine ⟨⟨hK.of_isClosed_subset (isClosed_tsupport _) (hm t), ht' Δ⟩, ?_⟩
  rw [← h₀, ← hF.evolution t]
  exact vector_ext ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector
end
