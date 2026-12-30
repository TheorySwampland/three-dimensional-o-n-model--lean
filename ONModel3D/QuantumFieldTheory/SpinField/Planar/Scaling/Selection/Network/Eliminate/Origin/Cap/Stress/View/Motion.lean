module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Compact

/-! The compact Ward identity for local observations at one fixed magnetic law. -/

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

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (shear shear_pair symmetric_sum)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Planar.Stress.Fixed (contraction)

variable {z : Config 2 n} {V : Point 2 → Point 2} {B : Fin n → Point 2 → Point 2} {y : Point 2}

theorem work_power_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark) (V : Point 2 → Point 2)
    (hy : Free₀ R₀ (Fin.cons y z)) :
    shearWork (tensorAt Λ Δ W η z) V y = power (tensorAt Λ Δ W η z) V y := by
  rw [shearWork,shear_pair (S.tensor_symmetric η hy) (S.tensor_trace η hy)]
  exact (symmetric_sum (S.tensor_symmetric η hy) (jac V y)).symm

theorem power_integrable_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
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

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (shear shear_pair symmetric_sum)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork

variable {z : Config 2 n} {η : Fin n → Mark} {V : Point 2 → Point 2} {r : Fin n → ℝ}
    {χ : Fin n → Point 2 → ℝ} {B : Fin n → Point 2 → Point 2}

theorem Motion.residual_power_view (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : View hν F p s T W κ M δ R₀ Λ) (ht : ∀ i, Surrounds R₀ z i (χ i))
    (ha : ∀ i, Acts Δ (z i) (η i) (B i) (r i)) (hg : ∀ i, V =ᶠ[𝓝 (z i)] B i) (y : Point 2) :
    power (tensorAt Λ Δ W η z) (V - ∑ i, fun u => χ i u • B i u) y =
      shearWork (tensorAt Λ Δ W η z) V y - ∑ i, density (tensorAt Λ Δ W η z) (B i) (χ i) y := by
  by_cases hy : Free₀ R₀ (Fin.cons y z)
  · rw [power_sub_sum (B := fun i u => χ i u • B i u) _ h.smooth (fun i => (ht i).smooth.smul (ha i).smooth),work_power_view S η V hy]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ =>
      power_cut_view S η (ha i).smooth (ha i).killing (ht i).smooth hy)
  · have he (i) : fderiv ℝ (χ i) y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hy ((ht i).slope y hm)
    rw [power_vanish _ (fun hm => hy (h.remainder hz ht hg y hm))]
    simp [shearWork,Planar.Stress.Fixed.contraction,h.flat hz hy,density,he]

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

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (shear shear_pair symmetric_sum)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Planar.Stress.Fixed (contraction)

variable {z : Config 2 n} {η : Fin n → Mark} {V : Point 2 → Point 2} {r : Fin n → ℝ}
    {χ : Fin n → Point 2 → ℝ} {B : Fin n → Point 2 → Point 2}

theorem Motion.compact_sum_view (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : View hν F p s T W κ M δ R₀ Λ) (hc : HasCompactSupport V)
    (ht : ∀ i, Surrounds R₀ z i (χ i)) (ha : ∀ i, Acts Δ (z i) (η i) (B i) (r i))
    (hg : ∀ i, V =ᶠ[𝓝 (z i)] B i) :
    (∫ y, shearWork (tensorAt Λ Δ W η z) V y) = ∑ i, charge (tensorAt Λ Δ W η z) (B i) (χ i) := by
  let H := tensorAt Λ Δ W η z
  let D (i : Fin n) (u : Point 2) := χ i u • B i u
  let P := V - ∑ i, D i
  have hs : ContDiff ℝ ∞ P := by
    refine h.smooth.sub ?_
    rw [show (∑ i, D i) = fun y => ∑ i, D i y from funext fun _ => Finset.sum_apply ..]
    exact ContDiff.sum fun i _ => (ht i).smooth.smul (ha i).smooth
  have hp : HasCompactSupport P :=
    hc.sub (HasCompactSupport.finset_sum (f := D) (fun i _ => (ht i).compact.smul_right))
  have hf : ∀ y ∈ tsupport P, Free₀ R₀ (Fin.cons y z) := h.remainder hz ht hg
  have hi (i : Fin n) : Integrable (density H (B i) (χ i)) := by
    have ht' := ht i
    refine (density_continuous ht'.smooth (ha i).smooth.continuous (fun y hy =>
      S.tensor_continuousAt _ (ht'.slope y hy))).integrable_of_hasCompactSupport ?_
    exact (ht'.compact.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _) (density_support _ _ _)
  have he : shearWork H V = fun y => power H P y + ∑ i, density H (B i) (χ i) y :=
    funext fun y => (eq_sub_iff_add_eq.mp (h.residual_power_view hz S ht ha hg y)).symm
  change (∫ y, shearWork H V y) = _
  rw [he,integral_add (power_integrable_view S η hs hp hf) (integrable_finsetSum _ fun i _ => hi i),
    power_zero_view S η hs hp hf,zero_add,integral_finsetSum _ fun i _ => hi i]
  rfl

theorem Motion.compact_view (h : Motion R₀ Δ η z V r) (hz : Free₀ R₀ z)
    (S : View hν F p s T W κ M δ R₀ Λ) (hc : HasCompactSupport V) :
    (∫ y, shearWork (tensorAt Λ Δ W η z) V y) =
      fderiv ℝ (mean Λ Δ W η) z (V ∘ z) + (∑ i, r i) * mean Λ Δ W η z := by
  choose B ha hg using h.match_at
  choose χ ht he using fun i => select_charge_view S η hz i (ha i)
  rw [h.compact_sum_view hz S hc ht ha hg,joint_apply_view S η hz,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,Function.comp_apply,(hg i).self_of_nhds]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
