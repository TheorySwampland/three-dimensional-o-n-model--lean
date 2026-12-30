module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Result

/-! One reading supplies both the lattice samples and the moving
stress insertion, at one common budget for every valid list. -/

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

open Equator.Rigid (axialUnit)
variable {P : ℝ} [Fintype ι]

theorem realize (S : Scene hν s T W κ M δ m X U K Λ) (hU : (U : Filter ℕ) ≤ atTop)
    (hP : 0 ≤ P) (hX : Input m X P) (hρ : 8192 < ρ)
    (hready : ∀ t ∈ Set.Icc (0:ℝ) 1, Ready ρ t) (hA : Starts R ρ A) :
    ∃ G : Slots → ℝ → ℝ, ∀ u, Valid u → ∀ t ∈ Set.Icc (0:ℝ) 1,
      Samples ν F (axialUnit hν) m.spacing m.radius X (Cap.move A Δ (ρ*R) t) u (Window.budget M) (G u t) ∧
      ∃ H : Point 2 → Tensor, Cap.Flow.Slotted G u ρ t H ∧
        HasDerivAt (G u) (∫ y, shearWork H (Cap.Flow.rigid (sites u) ρ t) y) t := by
  let G := moving Λ Δ W A R ρ
  refine ⟨G,fun u hu t ht => ?_⟩
  have hr := hready t ht
  have hD := hA.moved S.size hρ ht Δ
  have hs := Window.samples S hU hP hX hρ hr hu hD.compact hD.separate hD.outside
  obtain ⟨H,hq,he⟩ := slotted_sweep S hρ hr hu hD (G := G) (fun _ => rfl)
  refine ⟨hs,H,hq,?_⟩
  rw [he]
  exact moving_derivative S hU hX hρ hr hu ht hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve
end
