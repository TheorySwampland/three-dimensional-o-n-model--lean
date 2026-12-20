module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Record

/-! Joint readings of parallel sections conditioned on the transverse
torus projection, os/vector/bridge.md, lines 21–34 and 50–61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open MeasureTheory PhaseDiagram LayerChain Prism
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {i j : Fin N} {T K : Type} [AddCommGroup T] [Fintype T] [Fintype K]

def jointReading (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (k : Fin 3) (L : ℕ)
    (t : K → ℤ) (F : K → C(Pattern N (face k L),ℝ)) (U : T → Charge.Disc i j) : ℝ :=
  Twist.average (Twist.graphWeight Prod.fst (torusTarget p) (coupling β p (radii U)))
    (fun z => ∏ b, observeAngle hij p k L (t b) (F b) U z)

private def rowProduct (k : Fin 3) (L : ℕ) (t : K → ℤ)
    (F : K → C(Pattern N (face k L),ℝ)) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => ∏ b, F b (rowAt k (face k L) (t b) σ), continuous_finsetProd _ fun b _ =>
    (F b).continuous.comp (continuous_rowAt k (face k L) (t b))⟩

private theorem jointReading_eq (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (k : Fin 3) (L : ℕ)
    (t : K → ℤ) (F : K → C(Pattern N (face k L),ℝ)) :
    jointReading hij β p k L t F = angles hij β p
      ((rowProduct k L t F).comp ⟨extendPeriod p, continuous_extendPeriod N p⟩) := by
  funext U
  unfold jointReading angles
  apply congrArg (Twist.average _)
  funext z
  refine Finset.prod_congr rfl fun b _ => ?_
  refine congrArg (F b) (funext fun x => ?_)
  simp only [localRecord, rowAt, shiftRead, ContinuousMap.coe_mk, extendPeriod,
    Charge.joined, add_comm x.val]

theorem continuous_jointReading (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (k : Fin 3) (L : ℕ)
    (t : K → ℤ) (F : K → C(Pattern N (face k L),ℝ)) :
    Continuous (jointReading hij β p k L t F) := by
  rw [jointReading_eq]
  exact continuous_angles hij β p _

theorem integral_jointReading (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (k : Fin 3) (L : ℕ)
    (t : K → ℤ) (F : K → C(Pattern N (face k L),ℝ)) :
    (∫ σ, ∏ b, F b (rowAt k (face k L) (t b) σ) ∂(torusState N β p).toMeasure) =
      ∫ σ, jointReading hij β p k L t F (project i j σ) ∂(torusLaw N β p).toMeasure := by
  rw [jointReading_eq]
  exact (integral_periodLaw p (torusLaw N β p) (rowProduct k L t F).continuous).trans
    (integral_angles hij β p ((rowProduct k L t F).comp ⟨extendPeriod p, continuous_extendPeriod N p⟩))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
end
