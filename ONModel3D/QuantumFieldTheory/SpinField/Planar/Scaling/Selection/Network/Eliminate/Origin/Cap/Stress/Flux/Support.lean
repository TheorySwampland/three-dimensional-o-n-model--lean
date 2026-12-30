module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Insert

/-! The shear is supported away from the marks and the input.
Its contraction with the mixed stress is jointly continuous in the
observation point and the configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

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
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (shear shear_pair symmetric_sum)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork

variable {z : Config 2 n} {η : Fin n → Mark} {V : Point 2 → Point 2} {r : Fin n → ℝ}
    {χ : Fin n → Point 2 → ℝ} {B : Fin n → Point 2 → Point 2}

open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth killing)

variable {A L : ℝ} {y : Point 2}

/-- Outside a bounded set the motion agrees with the special conformal field. -/
def Ends (V : Point 2 → Point 2) (A L : ℝ) : Prop := ∀ y, L < ‖y‖ → V y = velocity A y

theorem Ends.nearby (h : Ends V A L) (hy : L < ‖y‖) : V =ᶠ[𝓝 y] velocity A :=
  ((continuous_norm.tendsto y).eventually_const_lt hy).mono h

theorem Ends.compact (h : Ends V A L) : HasCompactSupport (shear V) := by
  refine (isCompact_closedBall (0 : Point 2) L).of_isClosed_subset (isClosed_tsupport _) fun y hy => ?_
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun he => locally_flat (h.nearby he) (killing A) hy

theorem Motion.joint_work (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : Scene hν s T W κ M δ m X U K Λ) (y : Point 2) :
    ContinuousAt (fun p : Config 2 n × Point 2 =>
      shearWork (tensorAt Λ Δ W η p.1) V p.2) (z,y) := by
  by_cases hy : y ∈ tsupport (shear V)
  · have ht := S.tensor_continuous η (h.shear_safe hz hy)
    unfold shearWork Planar.Stress.Fixed.contraction
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (continuousAt_pi.mp (continuousAt_pi.mp ht i) j).mul
      ((Flow.shear_continuous h.smooth i j).comp continuous_snd).continuousAt
  · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hy)] with p hp
    simp [shearWork,Planar.Stress.Fixed.contraction,hp]

theorem Motion.integrable (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : Scene hν s T W κ M δ m X U K Λ) (he : Ends V A L) :
    Integrable (shearWork (tensorAt Λ Δ W η z) V) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun y =>
    (h.joint_work hz S y).comp (f := fun u => (z,u)) (continuous_const.prodMk continuous_id).continuousAt) ?_
  refine HasCompactSupport.intro he.compact.isCompact fun y hy => ?_
  simp [shearWork,Planar.Stress.Fixed.contraction,image_eq_zero_of_notMem_tsupport hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
