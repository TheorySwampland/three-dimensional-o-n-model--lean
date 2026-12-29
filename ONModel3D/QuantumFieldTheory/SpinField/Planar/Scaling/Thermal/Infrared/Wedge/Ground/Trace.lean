module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Configuration

/-! Both the empty insertion and the trace of a pair are invariant
preparations. Dilating the points preserves the same color tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

open Stress.Insertion Stress.Insertion.Radial
open Stress.Geometry
open Dose.Leg (Geometry Magnetic)
open Dose.Neutral.Dipole
open Uniqueness.Rank.Radial hiding step
open Dose.Leg.Insert (contracted)

variable {K : Kernel 2} {Δ e : ℝ}

theorem contracted_mem (K : Kernel 2) (Δ : ℝ) (a : Spin.Test) :
    contracted K Δ a ∈ Dose.Leg.Insert.neutral K Δ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)

theorem vacuum_mem (K : Kernel 2) (Δ : ℝ) : vacuum K Δ ∈ Dose.Leg.Insert.neutral K Δ := by
  have h : Spin.Invariant (fun _ : Spin.Color 0 => (1:ℝ)) := by
    intro U i
    simp [Spin.coefficient]
  let a : Spin.Test := ⟨emptyWord,fun _ => 1,h⟩
  have hh := contracted_mem K Δ a
  have he : contracted K Δ a = vacuum K Δ := by
    change (∑ i : Fin 0 → Fin 2, (1:ℝ) • vector (magneticExtension K) Δ
      (Spin.recolor emptyWord i)) = _
    rw [Fintype.sum_unique,one_smul,vacuum]
    exact congrArg (vector (magneticExtension K) Δ)
      (congrArg (Spin.recolor emptyWord) (by funext k; exact Fin.elim0 k))
  rwa [he] at hh

private def traceColor (l : Spin.Color 2) : ℝ := if l 0 = l 1 then 1 else 0

private theorem trace_fixed : Spin.Invariant traceColor := by
  intro U i
  let f := fun j : Fin 2 → Fin 2 => Spin.coefficient U i j * traceColor j
  have he := Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f
  rw [Fintype.sum_prod_type] at he
  have hh := U.inner_map_map (EuclideanSpace.single (i 1) 1) (EuclideanSpace.single (i 0) 1)
  have hU : ⟪U (EuclideanSpace.single (i 1) 1),U (EuclideanSpace.single (i 0) 1)⟫_ℝ =
      if i 0 = i 1 then 1 else 0 := by
    rw [hh]
    have he := EuclideanSpace.inner_single_left (i 1) (1 : ℝ)
      (EuclideanSpace.single (i 0) (1:ℝ) : EuclideanSpace ℝ (Fin 2))
    simpa [PiLp.single_apply,eq_comm] using! he
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct] at hU
  change (∑ j : Fin 2, U (EuclideanSpace.single (i 0) 1) j *
    U (EuclideanSpace.single (i 1) 1) j) = _ at hU
  rw [← he]
  simpa [f,Fin.sum_univ_two,Spin.coefficient,Fin.prod_univ_two,traceColor] using hU.symm

theorem trace_mem (K : Kernel 2) (Δ : ℝ) {v w : Point 2} (hp : Good (![v,w] : Config 2 2)) :
    traceAt K Δ v w ∈ Dose.Leg.Insert.neutral K Δ := by
  let a : Spin.Test := ⟨hp.word ![0,0],traceColor,trace_fixed⟩
  have ha := contracted_mem K Δ a
  have he : contracted K Δ a =
      ∑ j : Fin 2, state (magneticExtension K) Δ ![j,j] ![v,w] := by
    let f := fun i : Fin 2 → Fin 2 => traceColor i • state (magneticExtension K) Δ i ![v,w]
    have ht : contracted K Δ a = ∑ i, f i := by
      simp only [contracted,vector_eq_state]
      rfl
    rw [ht,← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ j : Fin 2, f ![i,j]) = _
    simp [f,traceColor]
  rw [he] at ha
  exact (Dose.Leg.Insert.neutral K Δ).smul_mem _ ha

theorem flow_mem (h : Geometry K Δ) (s : ℝ) (hs : UnitRadius s) :
    ∀ x ∈ Dose.Leg.Insert.neutral K Δ,
      flow (magneticExtension K) Δ s x ∈ Dose.Leg.Insert.neutral K Δ := by
  let F := flow (magneticExtension K) Δ s
  let W := Dose.Leg.Insert.neutral K Δ
  have hw : IsClosed (W : Set (Magnetic K Δ)) := Submodule.isClosed_topologicalClosure _
  suffices hc : W ≤ W.comap F.toLinearMap from fun _ hx => hc hx
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (hw.preimage F.continuous)
  rintro _ ⟨a,rfl⟩
  let b : Spin.Test := ⟨hs.word a.a,a.c,a.fixed⟩
  change flow (magneticExtension K) Δ s (contracted K Δ a) ∈ W
  have he : flow (magneticExtension K) Δ s (contracted K Δ a) =
      energy Δ a.a.length s • contracted K Δ b := by
    simp only [contracted,map_sum,map_smul,flow_vector h.conformal h.bounded hs,
      orbit,scaled,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm,vector_eq_state]
    rfl
  rw [he]
  exact W.smul_mem _ (contracted_mem K Δ b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground
end
