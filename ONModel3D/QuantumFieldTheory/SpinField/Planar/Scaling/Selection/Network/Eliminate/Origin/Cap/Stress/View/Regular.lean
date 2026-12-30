module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Pivot
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous charge and reordering of the stress and marked slots. -/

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

variable {χ : Point 2 → ℝ} {z : Config 2 n} {x : Point 2} {V : Point 2 → Point 2}

theorem charge_continuous_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : ∀ y ∈ tsupport (fderiv ℝ χ), Free₀ R₀ (Fin.cons y z)) (hV : Continuous V) :
    ContinuousAt (fun u => charge (tensorAt Λ Δ W η u) V χ) z := by
  let f (p : Config 2 n × Point 2) := density (tensorAt Λ Δ W η p.1) V χ p.2
  have he (u : Config 2 n) : charge (tensorAt Λ Δ W η u) V χ = ∫ y in tsupport (fderiv ℝ χ), f (u,y) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    exact image_eq_zero_of_notMem_tsupport fun hm => hy (density_support _ _ _ hm)
  simp_rw [he]
  refine integral_continuous (hc.fderiv ℝ).isCompact (free_pair_open R₀ n) hs ?_
  intro p hp
  have ht := S.tensor_continuous η hp
  unfold f density
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (((((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_snd).continuousAt.mul
    (((continuous_apply j).comp hV).comp continuous_snd).continuousAt).mul
    (continuousAt_pi.mp (continuousAt_pi.mp ht i) j))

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

variable {i : Fin (n+1)} {z : Config 2 (n+1)} {χ : Point 2 → ℝ}

theorem pivot_mean_view (S : View hν F p s T W κ M δ R₀ Λ) (i : Fin (n+1)) (η : Fin (n+1) → Mark)
    (h : Free₀ R₀ z) : mean Λ Δ W η z = lone Λ Δ W (η ∘ i.succAbove) (z ∘ i.succAbove) (η i) (z i) := by
  refine tendsto_nhds_unique ((S.limit η h).comp fine_diagonal)
    (((S.limit (pivot i η) (pivot_free i h)).comp fine_diagonal).congr fun e => ?_)
  exact congrArg Λ (pivot_array i η z e).symm

theorem pivot_density_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin (n+1) → Mark)
    (h : Screen R₀ (z i) (z ∘ i.succAbove) χ) (hz : Free₀ R₀ z) (V : Point 2 → Point 2) :
    density (tensorAt Λ Δ W η z) V χ = density (tensorAt Λ Δ W (pivot i η) (pivot i z)) V χ := by
  ext y
  by_cases hy : y ∈ tsupport (fderiv ℝ χ)
  · have he : tensorAt Λ Δ W η z y = tensorAt Λ Δ W (pivot i η) (pivot i z) y := by
      ext a b
      refine tendsto_nhds_unique (S.entry_limit η (pivot_slope h hz hy) a b)
        ((S.entry_limit (pivot i η) (h.slope hy) a b).congr fun e => ?_)
      rw [pivot_array i η z e]
      rfl
    simp only [density,he]
  simp [density,image_eq_zero_of_notMem_tsupport hy]

theorem pivot_charge_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin (n+1) → Mark)
    (h : Screen R₀ (z i) (z ∘ i.succAbove) χ) (hz : Free₀ R₀ z) (V : Point 2 → Point 2) :
    charge (tensorAt Λ Δ W η z) V χ = charge (tensorAt Λ Δ W (pivot i η) (pivot i z)) V χ :=
  congrArg (fun f : Point 2 → ℝ => ∫ y : Point 2, f y) (pivot_density_view S η h hz V)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
