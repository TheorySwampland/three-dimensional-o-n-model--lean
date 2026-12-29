module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Definition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite resolution of the low band by separated point words. A fixed
radial contraction takes every word into the smaller ball and still
reaches the whole band by the backward orbit property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Span

open Critical Stress QFTInfra.Foundation QFTInfra.CFT
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial
open Stress.Fixed.Construction.Visible.Volume (dense_point)
open scoped Classical

theorem robust {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Set E) (ha : Submodule.span ℝ A = ⊤) :
    ∃ S : Finset E, (↑S : Set E) ⊆ A ∧ ∃ ε > (0 : ℝ), ∀ U : Submodule ℝ E,
      (∀ x ∈ S, ∃ y ∈ U, ‖y-x‖ < ε) → U = ⊤ := by
  obtain ⟨S,hS,hcard,_,hi⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ A
  have hlin : LinearIndependent ℝ (fun i : ↥S => i.val) := hi
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hlin.eventually
  refine ⟨S,hS,ε,hε,?_⟩
  intro U hu
  choose f hf he using fun i : ↥S => hu i.val i.property
  have hb : LinearIndependent ℝ f :=
    hball (show dist f (fun i : ↥S => i.val) < ε by
      rw [dist_eq_norm,pi_norm_lt_iff hε]
      exact he)
  have hn : Fintype.card ↥S = Module.finrank ℝ E := by
    rw [Fintype.card_coe,hcard,ha,finrank_top]
  apply top_unique
  rw [← hb.span_eq_top_of_card_eq_finrank' hn]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact hf i

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem direction (s : Radial.System Q Δ) :
    let := s.finite 3
    Submodule.span ℝ {w : ↥(band Q Δ) | ∃ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n),
      Good x ∧ (∀ j, Critical.Interaction.radius (x j) < 1/4) ∧
      (band Q Δ).orthogonalProjectionOnto
        (state (magneticExtension (normalizedKernel Q)) Δ l x) = w} = ⊤ := by
  let := s.finite 3
  let G := magneticExtension (normalizedKernel Q)
  let P := (band Q Δ).orthogonalProjectionOnto
  let F := flow G Δ (1/8)
  have ht : UnitRadius (1/8) := by constructor <;> norm_num
  suffices ∀ U : Submodule ℝ (band Q Δ),
      (∀ a : Word, P (F (vector G Δ a)) ∈ U) → U = ⊤ by
    apply this
    intro a
    dsimp only [F]
    rw [flow_vector s.geometry.conformal s.geometry.bounded ht,orbit,scaled,map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.length,a.label,(1/8:ℝ) • a.point,
      a.good.shrink ht.1 ht.2,?_,rfl⟩)
    intro j
    rw [Pi.smul_apply,Geometry.interaction_radius,Geometry.radius_smul ht.1.le]
    linarith [a.inside j]
  intro U hu
  have hsub : Submodule.span ℝ (Set.range (vector G Δ)) ≤
      U.comap (P.comp F).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    exact hu a
  have hall (x : Space G Δ) : P (F x) ∈ U :=
    closure_minimal (show (Submodule.span ℝ (Set.range (vector G Δ)) : Set (Space G Δ)) ⊆
      (P.comp F) ⁻¹' (U : Set (band Q Δ)) from fun _ hx => hsub hx)
      (U.isClosed_of_finiteDimensional.preimage (P.comp F).continuous) (dense_point G Δ x)
  apply top_unique
  intro x _
  obtain ⟨z,_,hz,_⟩ := band_restore s.geometry.conformal s.geometry.bounded x.property ht
  have h := hall z
  change P (flow G Δ (1/8) z) ∈ U at h
  rw [hz] at h
  simpa only [P,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Span
end
