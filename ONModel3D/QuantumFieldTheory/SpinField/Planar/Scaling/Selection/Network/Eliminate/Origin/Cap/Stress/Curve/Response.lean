module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Travel.Result

/-! The response to another slot gives exactly the work of the
motion after rescaling the observation point. -/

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

variable [Fintype ι]

theorem slotted_sweep (S : Scene hν s T W κ M δ m X U K Λ) (hρ : 8192 < ρ)
    (hr : Ready ρ t) (hu : Valid u) (hD : Present R ρ D)
    {G : Slots → ℝ → ℝ} (hg : ∀ w, G w t = Window.reading Λ Δ W D R w ρ t) :
    ∃ H, Cap.Flow.Slotted G u ρ t H ∧
      (∫ y, shearWork H (Cap.Flow.rigid (sites u) ρ t) y) = sweep Λ Δ W D R u ρ t := by
  obtain ⟨H,hq,hH⟩ := Window.slotted S hρ hr hu hD.compact hD.separate hD.outside hg
  have he (y : Point 2) : shearWork H (Cap.Flow.rigid (sites u) ρ t) y =
      R^3 * marginal Λ Δ W D R u ρ t (R • y) := by
    rw [shearWork,← Travel.field_shear S.size hr u y]
    by_cases hv : shear (Travel.field R u ρ t) (R • y) = 0
    · simp [marginal,pointWork,shearWork,Planar.Stress.Fixed.contraction,hv]
    · have hy (i : ι) (x : Config 2 (D.term i).n) (hx : x ∈ tsupport (Window.weight (D.term i))) :
          Window.clear R u ρ t (D.term i) (y,x) := by
        have hf := hD.free S.size hρ i hx
        exact (Travel.field_motion (Δ := Δ) S.size hr hu (D.term i) hf).shear_safe
          (Window.config_free S.size hr hu hf) (subset_tsupport _ hv)
      refine window_pair S hD.compact hy fun a d => ?_
      simp_rw [Window.entry_eq]
      exact hH y hy a d
  refine ⟨H,hq,?_⟩
  simp_rw [he]
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => marginal Λ Δ W D R u ρ t (R • y)) S.size.le
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [smul_inv_smul₀ S.size.ne',hdim,smul_eq_mul] at hi
  rw [integral_const_mul,← hi,marginal_integral S hρ hr hu hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve
end
