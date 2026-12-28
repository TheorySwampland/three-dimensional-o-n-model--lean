module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Limit

/-! Pass the finite determinant inequality along one cofinal
family of widths. Endpoint bounds are uniform in the chain
length while the limiting matrix may be read at each fixed length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Insertion.Radial (Word energy)
open Endpoint (raw centers steps steps_upper steps_limit steps_pos Represents Layout
  outerWidth grows mesh_limit outer pairing)
open NonGaussian.Threshold (boxDensity)
open Equator.Rigid (line normalizedKernel)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ t : ℝ}
    {m : ℕ} {y : Config 2 m} {z : Spacing → Spacing}

theorem rate {K : Kernel 2} {C : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → ℕ+}
    (hν : IsFreeBoundaryState betaChi ν) (hc : 0 < C) (he : Wall.ContinuousEstimate C)
    (hz : Controlled z) (hw : Tendsto w l atTop)
    (hl : ∀ n (x y : Word), Tendsto (fun i => ∫ σ, Endpoint.inner z (w i) y σ *
      outer z (outerWidth (w i) n) x σ ∂ν.toMeasure) l (𝓝 (pairing K Δ n x y))) :
    Volume.AtRate K Δ C := by
  intro k x y
  choose A hA hu using fun i => inside hz hν (y i)
  choose B hB hv using fun j => outside hz hν (x j)
  refine ⟨C^k * (∏ i, A i) * (∏ j, B j),
    mul_pos (mul_pos (pow_pos hc _) (Finset.prod_pos fun i _ => hA i))
      (Finset.prod_pos fun j _ => hB j), ?_⟩
  intro n
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => pairing K Δ n (x i) (y j)
  let M (r : ι) : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j => ∫ σ, Endpoint.inner z (w r) (y i) σ *
      outer z (outerWidth (w r) n) (x j) σ ∂ν.toMeasure
  have hm : Tendsto M l (𝓝 L.transpose) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hl n (x j) (y i)
  have hd : Continuous (fun R : Matrix (Fin k) (Fin k) ℝ => R.det) := continuous_id.matrix_det
  have hlim := ((hd.tendsto _).comp hm).abs
  rw [Matrix.det_transpose] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [hw.eventually (eventually_all.mpr hu),
    ((grows n).comp hw).eventually (eventually_all.mpr hv)] with i hi hi'
  exact Endpoint.determinant_bound hν hc he (w i) n hi hi'

theorem determinant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hs : Scales Q Δ)
    (hu : 0 < line Q 1) (ht : Current.BoundedTwist)
    {C : ℝ} (hc : 0 < C) (he : Wall.ContinuousEstimate C) :
    Volume.AtRate (normalizedKernel Q) Δ C :=
  rate hν hc he (controlled hν hS hf ht (axis hu)) (grows_width h)
    (pairing_limit hν hS hf h hs hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale
end
