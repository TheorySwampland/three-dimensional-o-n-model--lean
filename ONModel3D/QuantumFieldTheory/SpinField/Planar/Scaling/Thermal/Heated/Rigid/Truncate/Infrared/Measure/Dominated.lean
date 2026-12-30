module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Measure.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Limit

/-! A common square-integrable envelope gives both angular limit conditions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}


open Uniqueness.Rank.Radial.Angular
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass_nonneg)
open NonGaussian.Bridge.Arm (readCharge)
open Infrared.Moving (pairer pairer_apply)
open Infrared.Moving.Copy (center_eq sign_test)
open Dose.Neutral.Dipole (vacuum emptyWord)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {n : ℕ} {l : ℕ → Observable → ℝ} {x : Magnetic r.K Δ}
    {a b : ℕ → Site} {N : ℕ → ℝ}

open Infrared.Moving.Kelvin.Mean (distinct measurable_mode moment_continuous)
open Response (domain cost moment tensor tensor_continuous)

variable {D : Set (Point 2)} {H : Config 2 n → ℝ}

include hd in
theorem dominated_mode (hD : IsCompact D) (hd' : ∀ z ∈ D, z ≠ 0 ∧ radius z < 1)
    (E : ℕ → Lattice.Angle →L[ℝ] ℝ) (q : Fin n → Bool)
    (ht : ∀ z, Good z → Tendsto (fun i => E i ((m.probe r i).mode q z))
      atTop (𝓝 (moment x q z)))
    (hH : MemLp H 2 (domain D n))
    (hb : ∀ᶠ i in atTop, ∀ᵐ z ∂domain D n, |E i ((m.probe r i).mode q z)| ≤ H z) :
    Response.Strong atTop D (interior D) (fun i z => E i ((m.probe r i).mode q z))
      (moment x q) ∧
    Response.Probed atTop D (interior D) (fun i z => E i ((m.probe r i).mode q z))
      (moment x q) := by
  let F i z := E i ((m.probe r i).mode q z)
  have hm (i) : Measurable (F i) :=
    (E i).continuous.measurable.comp (measurable_mode (m.probe r i) q).measurable
  have hl : ∀ᵐ z ∂domain D n, Tendsto (fun i => F i z) atTop (𝓝 (moment x q z)) :=
    (distinct hD n).mono fun z hz => ht z
      ⟨hz.1,fun j => (hd' _ (hz.2 j)).1,fun j => (hd' _ (hz.2 j)).2⟩
  have hc := moment_continuous hd.geometry hd' x q
  obtain ⟨hf,he,ha⟩ := Response.dominated (.of_forall hm) hl hH hb
  refine ⟨⟨hc,hf,he,ha⟩,hD,isOpen_interior,hc,⟨cost (domain D n) H,?_⟩,?_⟩
  · filter_upwards [he,hb] with i hi hu
    refine ⟨hi,integral_mono_ae hi.integrable_sq hH.integrable_sq ?_⟩
    filter_upwards [hu] with z hz
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hz 2)
  intro g hg
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have hw : MemLp (tensor g) 2 (domain D n) :=
    Response.local_square hg.compact_tensor (tensor_continuous g) Set.Subset.rfl
  have hi := (hH.integrable_mul hw).norm
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact .of_forall fun i => (hm i).aestronglyMeasurable.mul hw.aestronglyMeasurable
  · filter_upwards [hb] with i h
    filter_upwards [h] with z hz
    change ‖F i z * tensor g z‖ ≤ ‖H z * tensor g z‖
    rw [norm_mul,norm_mul,Real.norm_eq_abs (F i z),Real.norm_eq_abs (H z)]
    exact mul_le_mul_of_nonneg_right (hz.trans (le_abs_self _)) (norm_nonneg _)
  exact hl.mono fun z hz => hz.mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
