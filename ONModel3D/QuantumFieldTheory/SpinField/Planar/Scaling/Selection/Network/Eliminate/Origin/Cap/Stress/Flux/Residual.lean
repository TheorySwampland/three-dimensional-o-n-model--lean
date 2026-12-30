module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Change

/-! On the free set, contraction with the shear equals work against
the full derivative. Subtraction of a finite sum acts linearly on it. -/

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
open Planar.Stress.Fixed (contraction)

variable {z : Config 2 n} {V : Point 2 → Point 2} {B : Fin n → Point 2 → Point 2} {y : Point 2}

theorem free_add (hz : Free₀ R₀ z) (hy : y ∈ beyond R₀) (hn : y ∉ Set.range z) :
    Free₀ R₀ (Fin.cons y z) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨hn,hz.1⟩,?_⟩
  intro k
  cases k using Fin.cases with
  | zero => exact hy
  | succ k => exact hz.2 k

theorem work_power (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark) (V : Point 2 → Point 2)
    (hy : Free₀ R₀ (Fin.cons y z)) :
    shearWork (tensorAt Λ Δ W η z) V y = power (tensorAt Λ Δ W η z) V y := by
  rw [shearWork,shear_pair (S.tensor_symmetric η hy) (S.tensor_trace η hy)]
  exact (symmetric_sum (S.tensor_symmetric η hy) (jac V y)).symm

theorem power_vanish (H : Point 2 → Tensor) (hy : y ∉ tsupport V) : power H V y = 0 := by
  have hv := notMem_tsupport_iff_eventuallyEq.mp hy
  have he (j : Fin 3) : (fun p => V p j) =ᶠ[𝓝 y] fun _ => 0 :=
    hv.mono fun _ h => congrFun h j
  have hj (j i) : jac V y j i = 0 := by
    rw [jac,(he j).fderiv_eq,fderiv_const_apply]
    rfl
  simp [power,hj]

theorem power_integrable (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (hs : ∀ y ∈ tsupport V, Free₀ R₀ (Fin.cons y z)) :
    Integrable (power (tensorAt Λ Δ W η z) V) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun y => ?_)
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) ?_)
  · by_cases hy : y ∈ tsupport V
    · have ht := S.tensor_continuousAt η (hs y hy)
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact (continuousAt_pi.mp (continuousAt_pi.mp ht i) j).mul
        (((contDiff_pi.mp hV j).continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt
    refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    exact ((isClosed_tsupport V).isOpen_compl.eventually_mem hy).mono fun _ h => power_vanish _ h
  · refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
    exact Classical.byContradiction fun h => hy (power_vanish _ h)

theorem power_sub_sum (H : Point 2 → Tensor) (hV : ContDiff ℝ ∞ V) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (y : Point 2) :
    power H (V - ∑ k, B k) y = power H V y - ∑ k, power H (B k) y := by
  have he (j i : Fin 3) : jac (V - ∑ k, B k) y j i = jac V y j i - ∑ k, jac (B k) y j i := by
    have h (k : Fin n) : DifferentiableAt ℝ (fun p => B k p j) y :=
      (contDiff_pi.mp (hB k) j).differentiable (by simp) y
    simp only [jac,Pi.sub_apply,Finset.sum_apply]
    rw [fderiv_fun_sub ((contDiff_pi.mp hV j).differentiable (by simp) y)
      (DifferentiableAt.fun_sum (A := fun k p => B k p j) (fun k _ => h k)),
      fderiv_fun_sum (A := fun k p => B k p j) (fun k _ => h k),sub_apply,sum_apply]
  simp only [power,he,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (f := fun k i => ∑ j, H y i j * jac (B k) y j i)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
