module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Label

/-! Identify the two independent copies of Haar measure with one
product over the disjoint layers. The vertical couplings may still be
signed when computing an unnormalized Fourier coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Arm (labels labels_cons labels_nil)
open scoped ComplexConjugate

variable {I E : Type}

/-- Pack the first sample on the true layer and the second on the false layer. -/
def pack (I : Type) : Sample I →* (Bool × I → Circle) where
  toFun s i := if i.1 then s.1 i.2 else s.2 i.2
  map_one' := by funext i; cases i with | mk b j => cases b <;> rfl
  map_mul' s t := by funext i; cases i with | mk b j => cases b <;> rfl

theorem pack_apply (s : Sample I) (i : Bool × I) : (pack I s i : ℂ) = spin s i := by
  rcases i with ⟨_ | _, i⟩ <;> rfl

theorem pack_preserving (I : Type) [Fintype I] :
    MeasurePreserving (pack I) ((XY.product I).prod (XY.product I)) (XY.product (Bool × I)) := by
  apply MonoidHom.measurePreserving
  · apply continuous_pi
    rintro ⟨_ | _, i⟩
    · exact (continuous_apply i).comp continuous_snd
    · exact (continuous_apply i).comp continuous_fst
  · intro z
    refine ⟨(fun i => z (true, i), fun i => z (false, i)), ?_⟩
    funext i
    rcases i with ⟨_ | _, i⟩ <;> rfl
  · simp

theorem pack_labels (s : Sample I) (p : List (Bool × I)) :
    (labels p (pack I s) : ℂ) = (p.map (spin s)).prod := by
  induction p with
  | nil => exact Circle.coe_one
  | cons i p ih =>
    change ((pack I s i * labels p (pack I s) : Circle) : ℂ) =
      spin s i * (p.map (spin s)).prod
    rw [Circle.coe_mul, pack_apply, ih]

theorem pack_word (s : Sample I) (p n : List (Bool × I)) :
    XY.re ((labels p / labels n) (pack I s)) = word (spin s) p n := by
  change XY.re (labels p (pack I s) / labels n (pack I s)) = _
  rw [XY.re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, pack_labels, pack_labels]
  rfl

def coupling (g : Graph I E) (v : I → ℝ) : (Bool × E) ⊕ I → ℝ :=
  Sum.elim (fun x => g.coupling x.2) (fun i => 2 * v i)

variable [Fintype I] [Fintype E]

theorem pack_weight (g : Graph I E) (v : I → ℝ) (s : Sample I) :
    XY.angleWeight (double g 0 le_rfl).charge (coupling g v) 1 (pack I s) =
      tilt v s * (XY.angleWeight g.charge g.coupling 1 s.1 *
        XY.angleWeight g.charge g.coupling 1 s.2) := by
  simp only [XY.angleWeight, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    Pi.one_apply, mul_one, tilt, ← Real.exp_add]
  rw [add_comm]
  refine congrArg Real.exp (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl)
  change 2 * v i * XY.re (s.1 i / s.2 i) = v i * (2 * XY.re (s.1 i / s.2 i))
  ring

/-- No positivity assumption on the vertical interaction is needed here. -/
theorem physical_signed (g : Graph I E) (v : I → ℝ) (p n : List (Bool × I)) :
    physical g v p n = XY.coefficient (double g 0 le_rfl).charge (coupling g v)
      (labels p / labels n) / vacuum g 1 ^ 2 := by
  let q := labels p / labels n
  let F (z : Bool × I → Circle) :=
    XY.re (q z) * XY.angleWeight (double g 0 le_rfl).charge (coupling g v) 1 z
  have hc : Continuous F :=
    (XY.continuous_re.comp (map_continuous q)).mul (XY.continuous_angleWeight _ _ _)
  have hp := pack_preserving I
  rw [physical, mean, XY.coefficient]
  refine congrArg (· / vacuum g 1 ^ 2) ?_
  change _ = ∫ z, F z ∂XY.product (Bool × I)
  rw [← hp.map_eq, integral_map hp.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [F, q, pack_word, pack_weight, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
