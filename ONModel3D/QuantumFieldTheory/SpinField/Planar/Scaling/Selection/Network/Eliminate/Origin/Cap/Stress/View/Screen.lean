module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import Mathlib.Tactic.Ring

/-! The current against compact fields vanishes outside the marked points. Charges agree for different cutoffs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (symmetric_sum killing_zero)
open Planar.Stress.Fixed.Construction.Response (integrable_weight)

variable {V : Point 2 → Point 2} {χ : Point 2 → ℝ} {z : Config 2 n}

theorem power_cut_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hχ : ContDiff ℝ ∞ χ)
    {y : Point 2} (hy : Free₀ R₀ (Fin.cons y z)) :
    power (tensorAt Λ Δ W η z) (fun u => χ u • V u) y = density (tensorAt Λ Δ W η z) V χ y := by
  rw [power_product _ hV hχ,power_killing (H := tensorAt Λ Δ W η z)
    (S.tensor_symmetric η hy) (S.tensor_trace η hy) hk,mul_zero,add_zero]

theorem power_zero_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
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

end

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {χ ψ : Point 2 → ℝ} {x : Point 2} {z : Config 2 n} {V : Point 2 → Point 2}

theorem Screen.integrable_view (h : Screen R₀ x z χ) (S : View hν F p s T W κ M δ R₀ Λ)
    (η : Fin n → Mark) (μ : Mark) (hV : Continuous V) :
    Integrable (density (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) V χ) := by
  refine (density_continuous h.smooth hV fun y hy => S.tensor_continuousAt _ (h.slope hy)).integrable_of_hasCompactSupport ?_
  exact (h.compact.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _) (density_support _ _ _)

theorem charge_zero_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hf : ∀ y ∈ tsupport χ, Free₀ R₀ (Fin.cons y z)) : charge (tensorAt Λ Δ W η z) V χ = 0 := by
  have h := power_zero_view S η (hχ.smul hV) hc.smul_right (fun y hy => hf y (tsupport_smul_subset_left χ V hy))
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) h
  change density _ _ _ y = power (tensorAt Λ Δ W η z) (fun u => χ u • V u) y
  by_cases hy : y ∈ tsupport χ
  · exact (power_cut_view S η hV hk hχ (hf y hy)).symm
  · rw [power_product _ hV hχ,image_eq_zero_of_notMem_tsupport hy,zero_mul,add_zero]

theorem Screen.compare_view (h : Screen R₀ x z χ) (k : Screen R₀ x z ψ) (S : View hν F p s T W κ M δ R₀ Λ)
    (η : Fin n → Mark) (μ : Mark) (hV : ContDiff ℝ ∞ V) (hk : Killing V) :
    charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) V χ =
      charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) V ψ := by
  apply sub_eq_zero.mp
  unfold charge
  rw [← integral_sub (h.integrable_view S η μ hV.continuous) (k.integrable_view S η μ hV.continuous)]
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
    (charge_zero_view S (Fin.cons μ η) hV hk (h.smooth.sub k.smooth) (h.compact.sub k.compact) (fun _ hy => h.difference k hy))
  simp only [density,fderiv_fun_sub (h.smooth.differentiable (by simp) y) (k.smooth.differentiable (by simp) y),
    sub_apply,sub_mul,Finset.sum_sub_distrib]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
