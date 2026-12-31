module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import Mathlib.Tactic.Ring

/-! Killing flux of a compact cutoff supported outside both boxes vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Dual

section
open Traction.Flux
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
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {r : ℝ} {w : Point 2}

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (symmetric_sum killing_zero)
open Planar.Stress.Fixed.Construction.Response (integrable_weight)

variable {V : Point 2 → Point 2} {χ : Point 2 → ℝ}

theorem View.power_cut (S : View hν F p s T W κ M δ R₀ r w Λ)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hχ : ContDiff ℝ ∞ χ)
    {y : Point 2} (hy : Free R₀ r w y) :
    power (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0) (fun u => χ u • V u) y = density (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0) V χ y := by
  rw [power_product _ hV hχ,power_killing (H := tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0)
    (S.tensor_symmetric hy) (S.tensor_trace hy) hk,mul_zero,add_zero]

theorem View.power_zero (S : View hν F p s T W κ M δ R₀ r w Λ)
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (hs : ∀ y ∈ tsupport V, Free R₀ r w y) :
    (∫ y, power (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0) V y) = 0 := by
  let H := tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0
  have h₁ (j : Fin 3) : tsupport (fun y => V y j) ⊆ tsupport V :=
    tsupport_comp_subset (g := fun x : Point 2 => x j) rfl V
  have h₂ (j : Fin 3) : HasCompactSupport (fun y => V y j) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (h₁ j)
  have hi (i j : Fin 3) : Integrable (fun y => H y i j * jac V y j i) := by
    refine integrable_weight (((contDiff_pi.mp hV j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((h₂ j).fderiv_apply ℝ (axis i)) ?_
    intro y hy
    have he := S.tensor_continuousAt (hs y (h₁ j (tsupport_fderiv_apply_subset ℝ (axis i) hy)))
    exact continuousAt_pi.mp (continuousAt_pi.mp he i) j
  unfold power
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_finsetSum _ fun j _ => hi _ j]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  refine Eq.trans ?_ (S.conserved j (contDiff_pi.mp hV j) (h₂ j) fun y hy => hs y (h₁ j hy))
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun y => ?_)
  exact mul_comm _ _


theorem View.charge_zero (S : View hν F p s T W κ M δ R₀ r w Λ)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hf : ∀ y ∈ tsupport χ, Free R₀ r w y) : charge (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0) V χ = 0 := by
  have h := S.power_zero (hχ.smul hV) hc.smul_right (fun y hy => hf y (tsupport_smul_subset_left χ V hy))
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) h
  change density _ _ _ y = power (tensorAt Λ Δ W (Fin.elim0 : Fin 0 → Mark) 0) (fun u => χ u • V u) y
  by_cases hy : y ∈ tsupport χ
  · exact (S.power_cut hV hk hχ (hf y hy)).symm
  · rw [power_product _ hV hχ,image_eq_zero_of_notMem_tsupport hy,zero_mul,add_zero]


end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Dual
