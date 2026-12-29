module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Schwarz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Bond

/-! The centered nearest-neighbor bond supplies the original response
and the signed two-copy reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral
open Angular.Lattice (Angle DoubleAngle Probe)
open NonGaussian (betaChi)
open Thermal.Infrared.Moving (pairer)
open scoped Topology

variable {ν : Thermal.Bond.State}

private theorem average_integrable (ν : Thermal.Bond.State) (a : DoubleAngle) :
    Integrable (fun z => a (XY.points Site z.1,XY.points Site z.2))
      (ν.toMeasure.prod ν.toMeasure) :=
  Integrable.of_bound
    (a.continuous.comp (((XY.points Site).continuous.comp continuous_fst).prodMk
      ((XY.points Site).continuous.comp continuous_snd))).aestronglyMeasurable
    ‖a‖ (.of_forall fun _ => a.norm_coe_le_norm _)

def averageMap (ν : Thermal.Bond.State) : DoubleAngle →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := Lattice.average ν
       map_add' := fun a b => by
         simpa only [Lattice.average,ContinuousMap.add_apply] using
           integral_add (average_integrable ν a) (average_integrable ν b)
       map_smul' := fun c a => by
         simpa only [Lattice.average,ContinuousMap.smul_apply,RingHom.id_apply] using
           integral_smul (μ := ν.toMeasure.prod ν.toMeasure) c
             (fun z => a (XY.points Site z.1,XY.points Site z.2)) } : DoubleAngle →ₗ[ℝ] ℝ)
    1 (fun a => by
      change ‖Lattice.average ν a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      unfold Lattice.average
      simpa using norm_integral_le_of_norm_le_const (μ := ν.toMeasure.prod ν.toMeasure)
        (f := fun z => a (XY.points Site z.1,XY.points Site z.2))
        (C := ‖a‖) (.of_forall fun _ => a.norm_coe_le_norm _))

theorem averageMap_apply (ν : Thermal.Bond.State) (B : DoubleAngle) :
    averageMap ν B = Lattice.average ν B := rfl

def readPair (ν : Thermal.Bond.State) (Y : Angle) : DoubleAngle →L[ℝ] ℝ :=
  (averageMap ν).comp (ContinuousLinearMap.mul ℝ DoubleAngle (cut Y))

theorem readPair_apply (ν : Thermal.Bond.State) (Y : Angle) (B : DoubleAngle) :
    readPair ν Y B = Lattice.average ν (cut Y * B) := rfl

private theorem readPair_product (ν : Thermal.Bond.State) (Y a : Angle) :
    Lattice.mean ν (Y * a) = pairer ν (observable Y) a := rfl

theorem readPair_split (ν : Thermal.Bond.State) (Y a b : Angle) :
    readPair ν Y (Lattice.tensor a b) =
      (Real.sqrt 2)⁻¹ * (Lattice.mean ν a * pairer ν (observable Y) b -
        pairer ν (observable Y) a * Lattice.mean ν b) := by
  simp only [readPair_apply,cut,smul_mul_assoc,sub_mul,Lattice.tensor_mul,one_mul]
  rw [← averageMap_apply,map_smul,map_sub,averageMap_apply,averageMap_apply,
    Lattice.mean_tensor,Lattice.mean_tensor,readPair_product,readPair_product,smul_eq_mul]

def bondCharge : XY.Charge Site := XY.evaluation 0 / XY.evaluation (target (0,0))

def heatAngle (ν : Thermal.Bond.State) (c : ℝ) : Angle :=
  c • (Lattice.test bondCharge - ContinuousMap.const _ (readings ν (bondValue 2 (0,0))))

theorem heatAngle_observable (ν : Thermal.Bond.State) (c : ℝ) :
    observable (heatAngle ν c) = c • Thermal.Unit.U ν 0 := by
  ext σ
  simp only [heatAngle,observable,Thermal.Unit.U,ContinuousMap.comp_apply,
    ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.const_apply]
  rw [Lattice.test_apply,bondValue_apply,XY.inner_eq]
  rfl

theorem square_heatAngle (ν : Thermal.Bond.State) {c : ℝ} (hc : 0 ≤ c) :
    Replica.Square (-(cut (heatAngle ν c))) := by
  have he : -(cut (heatAngle ν c)) =
      (2 * (Real.sqrt 2)⁻¹ * c) • Replica.difference bondCharge := by
    ext z
    simp only [cut,heatAngle,ContinuousMap.neg_apply,ContinuousMap.smul_apply,
      ContinuousMap.sub_apply,ContinuousMap.const_apply,Lattice.tensor_apply,ContinuousMap.one_apply,
      Replica.difference,ContinuousMap.coe_mk,smul_eq_mul,Lattice.test]
    ring
  rw [he]
  exact Lattice.square_scale (Replica.square_difference _) (by positivity)

theorem readPair_nonpos (hν : IsFreeBoundaryState betaChi ν) {c : ℝ} (hc : 0 ≤ c)
    {B : DoubleAngle} (hB : Replica.Square B) : readPair ν (heatAngle ν c) B ≤ 0 := by
  have h := Lattice.square hν ((square_heatAngle ν hc).mul hB)
  rw [neg_mul,← averageMap_apply,map_neg,averageMap_apply,neg_nonneg] at h
  exact h

def measuredData {ι : Type*} (ν : Thermal.Bond.State) (ξ : ι → Probe) (c : ι → ℝ) : Data ι :=
  ⟨ξ,fun _ => Lattice.scalar ν,fun i => pairer ν (observable (heatAngle ν (c i))),
    fun i => readPair ν (heatAngle ν (c i))⟩

theorem measured_split {ι : Type*} (ν : Thermal.Bond.State) (ξ : ι → Probe) (c : ι → ℝ)
    (i : ι) (a b : Angle) :
    (measuredData ν ξ c).pair i (Lattice.tensor a b) =
      (Real.sqrt 2)⁻¹ * ((measuredData ν ξ c).mean i a * (measuredData ν ξ c).read i b -
        (measuredData ν ξ c).read i a * (measuredData ν ξ c).mean i b) :=
  readPair_split ν _ a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
