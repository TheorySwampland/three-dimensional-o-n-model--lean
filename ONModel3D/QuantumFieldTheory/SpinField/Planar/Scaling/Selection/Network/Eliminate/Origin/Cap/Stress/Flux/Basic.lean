module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import Mathlib.Tactic.Ring

/-! Local flux and work against a velocity field. The displacement and
dilation charges use the same scalar cutoff. -/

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

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (symmetric_sum killing_zero)
open Planar.Stress.Fixed.Construction.Response (integrable_weight)

variable {V : Point 2 → Point 2} {χ : Point 2 → ℝ} {z : Config 2 n}

/-- Local flux density. -/
def density (H : Point 2 → Tensor) (V : Point 2 → Point 2) (χ : Point 2 → ℝ) (y : Point 2) : ℝ :=
  ∑ i, ∑ j, (fderiv ℝ χ y (axis i) * V y j) * H y i j

def charge (H : Point 2 → Tensor) (V : Point 2 → Point 2) (χ : Point 2 → ℝ) : ℝ :=
  ∫ y, density H V χ y

/-- The work of a field of arbitrary strain. -/
def power (H : Point 2 → Tensor) (V : Point 2 → Point 2) (y : Point 2) : ℝ :=
  ∑ i, ∑ j, H y i j * jac V y j i

theorem power_killing {H : Point 2 → Tensor} {y : Point 2}
    (hs : (H y).IsSymm) (ht : (H y).trace = 0) (h : Killing V) :
    power H V y = 0 := (symmetric_sum hs (jac V y)).trans (killing_zero hs ht h y)

theorem power_product (H : Point 2 → Tensor) (hV : ContDiff ℝ ∞ V) (hχ : ContDiff ℝ ∞ χ) (y : Point 2) :
    power H (fun u => χ u • V u) y = density H V χ y + χ y * power H V y := by
  simp only [density,power,jac,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (hχ.differentiable (by simp) y) ((contDiff_pi.mp hV j).differentiable (by simp) y),
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem power_cut (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hχ : ContDiff ℝ ∞ χ)
    {y : Point 2} (hy : Free₀ R₀ (Fin.cons y z)) :
    power (tensorAt Λ Δ W η z) (fun u => χ u • V u) y = density (tensorAt Λ Δ W η z) V χ y := by
  rw [power_product _ hV hχ,power_killing (H := tensorAt Λ Δ W η z)
    (S.tensor_symmetric η hy) (S.tensor_trace η hy) hk,mul_zero,add_zero]

theorem power_zero (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (hs : ∀ y ∈ tsupport V, Free₀ R₀ (Fin.cons y z)) :
    (∫ y, power (tensorAt Λ Δ W η z) V y) = 0 := by
  let H := tensorAt Λ Δ W η z
  have h₁ (j : Fin 3) : tsupport (fun y => V y j) ⊆ tsupport V :=
    tsupport_comp_subset (g := fun x : Point 2 => x j) rfl V
  have h₂ (j : Fin 3) : HasCompactSupport (fun y => V y j) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (h₁ j)
  have hi (i j : Fin 3) : Integrable (fun y => H y i j * jac V y j i) := by
    refine integrable_weight (((contDiff_pi.mp hV j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((h₂ j).fderiv_apply ℝ (axis i)) ?_
    intro y hy
    have he := S.tensor_continuousAt η (hs y (h₁ j (tsupport_fderiv_apply_subset ℝ (axis i) hy)))
    exact continuousAt_pi.mp (continuousAt_pi.mp he i) j
  unfold power
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_finsetSum _ fun j _ => hi _ j]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  refine Eq.trans ?_ (S.conserved η j (contDiff_pi.mp hV j) (h₂ j) fun y hy => hs y (h₁ j hy))
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun y => ?_)
  exact mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
