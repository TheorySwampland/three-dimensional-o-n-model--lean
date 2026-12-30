module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Chain
import Mathlib.Tactic.Linarith

/-! Differentiate the exterior integral in its original variables
and put the new integral back in the transported variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (Tensor magneticExtension)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux (jac)
open Planar.Stress.WardFlux.Single (Killing)
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Packing (sites)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready shear)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Planar.Stress.Multiple.Expansion.Window (Block)

variable {ρ t : ℝ} {u : Slots} {b : Block}
    {ι : Type} {A D : Planar.Stress.Multiple.Expansion.Window.Table ι}

variable {P : ℝ}

theorem block_derivative (S : Scene hν s T W κ M δ m X U K Λ)
    (hU : (U : Filter ℕ) ≤ atTop) (hX : Input m X P)
    (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hA : Starts R ρ A) (j : ι) :
    HasDerivAt (fun r => ∫ x, Window.weight ((Cap.move A Δ (ρ*R) r).term j) x *
      blockMean Λ Δ W R u ρ r (A.term j) x)
      (∫ x, Window.weight ((Cap.move A Δ (ρ*R) t).term j) x *
        blockWork Λ Δ W R u ρ t (A.term j) x) t := by
  have hs := mul_pos (show 0 < ρ by linarith only [hρ]) S.size
  have hv := weighted_derivative (t := t) (f := transported Λ Δ W R u ρ (A.term j))
    (v := fun x => multiplier Δ (ρ*R) t x * blockWork Λ Δ W R u ρ t (A.term j) (Cap.transport (ρ*R) t ∘ x))
    (Window.weight_continuous (A.term j)) (Window.weight_compact (hA.compact j))
    (fun _ hx => transported_regular S hρ hr hu (hA.off j hx) (hA.transport_free S.size hρ ht j hx))
    (fun _ hx => transported_derivative S hU hX hρ hr hu (hA.off j hx) (hA.transport_free S.size hρ ht j hx))
  rw [Window.integral_move A Δ _ hA.compact hA.outside hs t j]
  refine hv.congr_of_eventuallyEq (.of_forall fun r => ?_)
  exact Window.integral_move A Δ _ hA.compact hA.outside hs r j (blockMean Λ Δ W R u ρ r (A.term j))

variable [Fintype ι]

def moving (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (A : Planar.Stress.Multiple.Expansion.Window.Table ι) (R ρ : ℝ) (u : Slots) (t : ℝ) : ℝ :=
  Window.reading Λ Δ W (Cap.move A Δ (ρ*R) t) R u ρ t

theorem moving_derivative (S : Scene hν s T W κ M δ m X U K Λ)
    (hU : (U : Filter ℕ) ≤ atTop) (hX : Input m X P)
    (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hA : Starts R ρ A) :
    HasDerivAt (moving Λ Δ W A R ρ u) (sweep Λ Δ W (Cap.move A Δ (ρ*R) t) R u ρ t) t := by
  have he (r : ℝ) : moving Λ Δ W A R ρ u r =
      ∑ j, A.coeff j * ∫ x, Window.weight ((Cap.move A Δ (ρ*R) r).term j) x *
        blockMean Λ Δ W R u ρ r (A.term j) x := by
    simp only [moving,Window.reading,Window.weight,blockMean,Window.config,Window.marks,
      move_coeff,mul_assoc]
    rfl
  rw [funext he]
  exact HasDerivAt.fun_sum fun j _ => (block_derivative S hU hX hρ hr hu ht hA j).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve
end
