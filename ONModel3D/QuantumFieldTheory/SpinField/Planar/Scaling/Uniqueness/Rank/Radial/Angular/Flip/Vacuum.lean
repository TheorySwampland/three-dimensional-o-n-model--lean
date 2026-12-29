module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Neutral

/-! A half-turn fixes the empty word and carries charge-zero sheets
to charge-zero sheets without changing their radial energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg (half pair_lt)
open Thermal.Dose

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum emptyWord)

theorem flip_vacuum (g : Geometry K Δ) (i : Fin 3) :
    Leg.flip K Δ i (vacuum K Δ) = vacuum K Δ := by
  rw [vacuum,vector_eq_state,Leg.flip,turn_state g.conformal (pair_lt i).ne _ _ emptyWord.good]
  exact congrArg (state _ _ _) (funext fun j => Fin.elim0 j)

theorem flip_neutral (g : Geometry K Δ) (i : Fin 3) {v : Magnetic K Δ}
    (hv : v ∈ neutral K Δ) : Leg.flip K Δ i v ∈ neutral K Δ := by
  rw [neutral_eq] at hv ⊢
  let W := (Submodule.span ℝ (balanced K Δ)).topologicalClosure
  have h : W ≤ W.comap (Leg.flip K Δ i).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (Leg.flip K Δ i).continuous)
    rintro _ ⟨a,ha,rfl⟩
    change Leg.flip K Δ i (a.value K Δ) ∈ W
    rw [a.flip_value g]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a.turn i,ha,rfl⟩)
  exact h hv

theorem flip_eigen (g : Geometry K Δ) (i : Fin 3) {d : ℝ} {v : Magnetic K Δ}
    (hv : Eigen (magneticExtension K) Δ d v) :
    Eigen (magneticExtension K) Δ d (Leg.flip K Δ i v) :=
  hv.turn g.conformal g.bounded (pair_lt i).ne _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
