module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Geometry

/-! # A joint budget for all three marked posterior errors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local
open Stress.Fixed.Construction.Response
open Response.Price (centerTV motionSlots dimension_le card_le_dimension Slot slot_probe slot_bracket)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I}
    {b : Spacing} {u : Set (Point 2)} {h a B m D R w E G : ℝ} {n ρ : ℕ}
    {η : Fin ρ ↪ I × Fin 2}

open Mesh.Chain

variable {V : Jet} {H : Potential} {C K F : ℝ}

def budget (h a B m : ℝ) (ρ : ℕ) (D R C K E G : ℝ) :=
  (D + 1) * sumPrice h a B m ρ D R C E +
    144 * D ^ 2 * rigidCost R C K * (shiftPrice h a B m ρ D R E + G)

/-- A single price for the local replacements, the two remote sums,
and the total motion. The selected remote labels and the motion bound
can be used unchanged in the centered marked identity. -/
theorem Design.totalPrice (ht : Design T ν b u η h a B m D R w E G)
    (hG : 0 ≤ G) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hH : ∀ x y, H y x = -H x y)
    (hv : ∀ j, T.pos j ∉ u → V (T.pos j) = 0)
    (hh : ∀ j k, T.pos j ∉ u → T.pos k ∉ u → H (T.pos j) (T.pos k) = 0)
    (hl : LocalBound V (edgeFlux H) 0 R C 0)
    (hk : ∀ j k, |H (T.pos j) (T.pos k)| ≤ K)
    (P : Report.Plan T V H w) (hp : ∀ i, Paid ν b h E (P i)) :
    ∃ j k E₀, MeanAbs (joint ν I).toMeasure
        (fun p => Report.motionError ν T V H p * Report.mark T η m p) E₀ ∧
      Report.localCost ν P h a B m ρ + Report.farPrice ν T V H h a B m w ρ j k + E₀ ≤
        budget h a B m ρ D R C K E G := by
  have hr := ht.radius
  have hc : 0 ≤ rigidCost R C K := by unfold rigidCost; positivity
  have hb := bound ht hG hc hH hv hh (ht.vertex hC hK hl) (ht.edge hC hK hl hk)
  obtain ⟨j,k,hf⟩ := ht.farPrice hC hl hv hh
  refine ⟨j,k,_,hb,?_⟩
  unfold budget
  refine add_le_add ?_ le_rfl
  rw [add_mul,one_mul]
  exact add_le_add (ht.localCost hC hl P hp) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
