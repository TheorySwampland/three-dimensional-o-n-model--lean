module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Extraction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Moment
import NonzeroQFT.MomentBound
import NonzeroQFT.MomentTruncation

/-! Use the pressure estimate at twice the requested tilt on each color. The full Schwartz vector then follows by the product inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory NonGaussian Filter
open Meet.Restart (boxUnit)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Q : FieldLaw 2} {a : ℕ → Spacing}

theorem component_laplace (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun i => law ν S (boxUnit hν) (a i)) atTop (𝓝 Q))
    (j : Fin 2) (f : RealTest) (t : ℝ) :
    MemLp (fun ω : Field 2 => Real.exp (t * ω (componentTest j f))) 2 Q.toMeasure := by
  let X := fun ω : Field 2 => Real.exp (t * ω (componentTest j f))
  have hx : Continuous X := (continuous_const.mul (continuous_eval_const _)).rexp
  let hF := lattice_scaled hS (boxUnit hν)
  apply (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr
  have hI := Mesh.input_of_free hν
  have hh := NonzeroQFT.integrable_sq_and_integral_le_of_tendsto hl hx
    (fun i => hF.integrable ν _ (hx.pow 2))
    (C := Real.exp (((2*t)*(envelopeConstant*testSize f))^2))
  refine (hh fun i => ?_).1
  have hx' : Continuous (fun ω => X ω ^ 2) := hx.pow 2
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map (hF (a i)).1.aemeasurable
    hx'.aestronglyMeasurable]
  simp only [X,← Real.exp_natCast_mul,Nat.cast_ofNat,← mul_assoc (2:ℝ) t]
  exact hI.pressure.integral_exp_le_sq hI.reflected.stationary hF (a i) j f (2*t)

theorem vector_laplace (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun i => law ν S (boxUnit hν) (a i)) atTop (𝓝 Q))
    (f : SpinTest 2) (t : ℝ) :
    Integrable (fun ω : Field 2 => Real.exp (t * ω f)) Q.toMeasure := by
  have hi (j : Fin 2) := component_laplace hν hS hl j (projectTest (N := 2) j f) t
  refine ((hi 0).integrable_mul (hi 1)).congr (.of_forall fun ω => ?_)
  have he := congrArg ω (sum_component_project f)
  change ω (∑ i : Fin 2, componentTest (N := 2) i (projectTest (N := 2) i f)) = ω f at he
  rw [Fin.sum_univ_two,map_add] at he
  simp only [Pi.mul_apply,← Real.exp_add,← mul_add,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
