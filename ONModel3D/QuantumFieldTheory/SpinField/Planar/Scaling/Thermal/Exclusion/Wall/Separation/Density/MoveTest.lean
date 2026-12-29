module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Integral
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint

/-! A bounded continuous magnetic decision follows a lattice translation
whose displacement converges in physical units. Only the original field
law is used. The filter may also index the insertion widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Heated.Exterior.Joint (transport continuous_transport moving sample_at)

def follow (x : Point 2) (F : Field 2 →ᵇ ℝ) : Field 2 →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun ω => F (transport x ω))
    (F.continuous.comp (continuous_transport.comp (continuous_const.prodMk continuous_id)))
    ‖F‖ (fun _ => F.norm_coe_le_norm _)

@[simp] theorem follow_zero (F : Field 2 →ᵇ ℝ) : follow 0 F = F := by
  ext ω
  have he : transport 0 ω = ω := by
    apply ContinuousLinearMap.ext
    intro g
    change ω (g.compSubConstCLM ℝ (0 : Point 2)) = _
    congr 1
    ext x
    simp
  exact congrArg F he

private theorem moving_test {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    {x : ι → T} {y : T} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (hx : Tendsto x l (𝓝 y))
    {F : T → Field 2 → ℝ} (hF : Continuous (fun p : Field 2 × T => F p.2 p.1))
    {C : ℝ} (hC : ∀ t ω, ‖F t ω‖ ≤ C) (h : Realizes ν S p u Q) :
    Tendsto (fun i => ∫ σ, F (x i) (Window.normalized h (j i) σ) ∂vacuum) l
      (𝓝 (∫ ω, F y ω ∂Q.toMeasure)) := by
  let μ (r : ℕ) := law ν S (probeUnit ν S p) (Window.mesh h r)
  have ht : Tendsto (fun z : ℕ × T => ∫ ω, F z.2 ω ∂(μ z.1).toMeasure)
      (atTop ×ˢ 𝓝 y) (𝓝 (∫ ω, F y ω ∂Q.toMeasure)) := by
    refine tendsto_iff_seq_tendsto.mpr fun w hw => ?_
    exact moving (F := F) (h.limit.1.comp (tendsto_fst.comp hw))
      (tendsto_snd.comp hw) hF hC
  refine (ht.comp (hj.prodMk hx)).congr fun i => ?_
  have hc : Continuous (F (x i)) := hF.comp (continuous_id.prodMk continuous_const)
  change (∫ ω, F (x i) ω ∂(law ν S (probeUnit ν S p) (Window.mesh h (j i))).toMeasure) = _
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    ((lattice_scaled hS (probeUnit ν S p)) _).1.aemeasurable hc.aestronglyMeasurable]
  exact congrArg (fun R : ProbabilityMeasure (SpinConfiguration 2) =>
    ∫ σ, F (x i) (Window.normalized h (j i) σ) ∂R.toMeasure)
    (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)

def placement (h : Realizes ν S p u Q) (j : ι → ℕ) (v : ι → Site) (i : ι) :=
  Stress.position (Window.mesh h (j i)) (v i)

theorem shift_test (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (hv : Tendsto (placement h j v) l (𝓝 x))
    (F : Field 2 →ᵇ ℝ) :
    Tendsto (fun i => loss vacuum (shift (v i) (F ∘ Window.normalized h (j i)))
      (follow x F ∘ Window.normalized h (j i))) l (𝓝 0) := by
  let A (y : Point 2) (ω : Field 2) := |F (transport y ω) - F (transport x ω)|
  have hc : Continuous (fun z : Field 2 × Point 2 => A z.2 z.1) :=
    ((F.continuous.comp (continuous_transport.comp (continuous_snd.prodMk continuous_fst))).sub
      ((follow x F).continuous.comp continuous_fst)).abs
  have hb (y ω) : ‖A y ω‖ ≤ ‖F‖ + ‖F‖ := by
    dsimp only [A]
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub ..).trans (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _))
  have ht := moving_test (F := A) hν hS hj hv hc hb h
  have hz : A x = fun _ => 0 := funext fun ω => by simp [A]
  rw [hz,integral_zero] at ht
  refine ht.congr fun i => integral_congr_ae (.of_forall fun σ => ?_)
  exact congrArg (fun t => |t - F (transport x (Window.normalized h (j i) σ))|)
    (sample_at ν hS p (Window.mesh h (j i)) F (v i) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
