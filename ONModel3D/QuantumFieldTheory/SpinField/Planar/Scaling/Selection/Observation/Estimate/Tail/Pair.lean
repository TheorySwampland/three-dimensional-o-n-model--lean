module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Region
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Covariance

/-! The box-normalized two-point form is jointly bounded in the same
sampling seminorm for both inputs. The inputs may depend on the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian MeasureTheory
open Observation.Lattice (term value)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (a : Spacing)

def covariance (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (f g : RealTest) : ℝ := value ν a (fun _ => 0) ![f, g]

theorem covariance_sub (f g p : RealTest) :
    covariance ν a (f - g) p = covariance ν a f p - covariance ν a g p := by
  let L := slotLinear (fun _ : Fin 2 => 0) (fun _ => p) 0 ν a
  have he (q) : covariance ν a q p = L q := by
    unfold covariance
    change _ = value ν a (fun _ => 0) (Function.update (fun _ : Fin 2 => p) 0 q)
    congr 1
    funext i
    fin_cases i <;> simp
  rw [he, he, he, map_sub]

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem covariance_integral (f g : RealTest) :
    covariance ν a f g =
      ∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g)
        ∂(ν.map (latticeField (N := 2)
          (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg) a)).toMeasure := by
  let hF := isLatticeField (N := 2)
    (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg)
  have he : covariance ν a f g = _ :=
    (Mesh.hasSum_moment hF a (fun _ => 0) ![f, g]).tsum_eq
  simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem covariance_comm (f g : RealTest) : covariance ν a f g = covariance ν a g f := by
  rw [covariance_integral a hν, covariance_integral a hν]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem covariance_le (f g : RealTest) :
    |covariance ν a f g| ≤ envelopeConstant ^ 2 * testSize f * testSize g := by
  let hi := Mesh.input_of_free hν
  let z := varianceUnit ν hi.positive.twoPoint_nonneg
  let hF := isLatticeField (N := 2) z
  let μ := ν.map (latticeField (N := 2) z a)
  have hs (q : RealTest) : Integrable (fun ω => (ω (componentTest 0 q)) ^ 2) μ.toMeasure :=
    hF.integrable ν a ((continuous_eval_const (componentTest 0 q)).pow 2)
  have hb (q : RealTest) : Real.sqrt (∫ ω, (ω (componentTest 0 q)) ^ 2 ∂μ.toMeasure) ≤
      envelopeConstant * testSize q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg envelopeConstant_pos.le (apply_nonneg _ _), ?_⟩
    unfold μ
    rw [hF.power_integral]
    exact integral_component_sq_le hi.reflected.stationary hF a 0 q
  rw [covariance_integral a hν]
  exact (OrderedPhase.Wick.abs_integral_mul_le_sqrt (hs f) (hs g)).trans
    ((mul_le_mul (hb f) (hb g) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hb f))).trans_eq
      (by ring))

theorem covariance_compare (f g F G : RealTest) :
    |covariance ν a f g - covariance ν a F G| ≤
      envelopeConstant ^ 2 * testSize (f - F) * testSize g +
      envelopeConstant ^ 2 * testSize (g - G) * testSize F := by
  have he : covariance ν a f g - covariance ν a F G =
      covariance ν a (f - F) g + covariance ν a (g - G) F := by
    rw [covariance_sub, covariance_sub, covariance_comm a hν g F, covariance_comm a hν G F]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (covariance_le a hν _ _) (covariance_le a hν _ _))

theorem transported_pair (f : RealTest) :
    transported ν a (fun _ => 0) (fun _ : Fin 2 => f) = 2 * covariance ν a (stencil a f) f := by
  have h (u v : RealTest) :
      Function.update (fun _ : Fin 2 => v) 0 u = ![u,v] ∧
      Function.update (fun _ : Fin 2 => v) 1 u = ![v,u] := by
    constructor <;> funext i <;> fin_cases i <;> simp
  rw [transported_eq _ _ a hν, variationAt, Fin.sum_univ_two, (h _ _).1, (h _ _).2, two_mul]
  exact congrArg (covariance ν a (stencil a f) f + ·) (covariance_comm a hν f _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
end
