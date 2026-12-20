module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisMean
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CubicReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Rank

/-! The two linear maps of longitudinal-zero/short.md, lines 30–48 and 83,
and proof.md, lines 114–122. The response neighborhood gives dependence
on the whole cubic coefficient space, including at zero signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory

variable {N : ℕ+} {U V : Spin N → ℝ} (ν : ProbabilityMeasure (SpinConfiguration N))

theorem continuous_cubicReading (hU : Continuous U) (a : Fin 4 → ℝ) :
    Continuous (cubicReading U a) :=
  (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cubic a x).continuousAt).comp hU

def ratioMap (hU : Continuous U) (hV : Continuous V) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun a := readingRatio ν V (cubicReading U a)
  map_add' a b := by
    rw [map_add, readingRatio_add ν hV (continuous_cubicReading hU a)
      (continuous_cubicReading hU b)]
  map_smul' c a := by
    rw [map_smul, readingRatio_smul, RingHom.id_apply, smul_eq_mul]

theorem ratioMap_apply (hU : Continuous U) (hV : Continuous V) (a : Fin 4 → ℝ) :
    ratioMap ν hU hV a = readingRatio ν V (cubicReading U a) := rfl

theorem ratioMap_single (hU : Continuous U) (hV : Continuous V) (k : Fin 4) :
    ratioMap ν hU hV (Pi.single k 1) = readingRatio ν V (U ^ k.val) := by
  rw [ratioMap_apply, cubicReading_single]

section Maps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (W : (Spin N → ℝ) →ₗ[ℝ] E)

def signalMap (U : Spin N → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] E :=
  W.comp (cubicReading U)

theorem signalMap_apply (U : Spin N → ℝ) (a : Fin 4 → ℝ) :
    signalMap W U a = W (cubicReading U a) := rfl

theorem signalMap_single (U : Spin N → ℝ) (k : Fin 4) :
    signalMap W U (Pi.single k 1) = W (U ^ k.val) := by
  rw [signalMap_apply, cubicReading_single]

def companionMap (hU : Continuous U) (hV : Continuous V) : (Fin 4 → ℝ) →ₗ[ℝ] E :=
  W.comp (axisCubic V U) - (ratioMap ν hU hV).smulRight (W V)

theorem companionMap_sub (hU : Continuous U) (hV : Continuous V) (a : Fin 4 → ℝ) :
    companionMap ν W hU hV a =
      W (V * cubicReading U a) - readingRatio ν V (cubicReading U a) • W V := rfl

theorem companionMap_apply (hU : Continuous U) (hV : Continuous V) (a : Fin 4 → ℝ) :
    companionMap ν W hU hV a =
      W (Sparse.weightedProduct (cubicReading U a) V (readingRatio ν V (cubicReading U a))) := by
  rw [companionMap_sub, ← map_smul, ← map_sub]
  apply congrArg W
  funext s
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Sparse.weightedProduct,
    mul_sub, mul_comm (V s) (readingRatio ν V (cubicReading U a))]

theorem companionMap_single (hU : Continuous U) (hV : Continuous V) (k : Fin 4) :
    companionMap ν W hU hV (Pi.single k 1) =
      W (V * U ^ k.val) - readingRatio ν V (U ^ k.val) • W V := by
  rw [companionMap_sub, cubicReading_single]

end Maps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : (Spin N → ℝ) →ₗ[ℝ] E) (hU : Continuous U) (hV : Continuous V)
    (hs : ∀ a, IsRecordResponse (cubic a) →
      companionMap ν W hU hV a ∈ Submodule.span ℝ {signalMap W U a})

include hs

theorem signal_dependent (a : Fin 4 → ℝ) :
    ¬ LinearIndependent ℝ ![signalMap W U a, companionMap ν W hU hV a] := by
  obtain ⟨S, ho, hb, hS⟩ := exists_record_neighborhood
  exact not_linearIndependent_of_open _ _ ho ⟨base, hb⟩ (fun x hx => hs x (hS x hx)) a

theorem exists_companion_scalar {a b : Fin 4 → ℝ}
    (hi : LinearIndependent ℝ ![signalMap W U a, signalMap W U b]) :
    ∃ γ : ℝ, companionMap ν W hU hV = γ • signalMap W U :=
  exists_common_scalar_of_dependent _ _ (signal_dependent ν W hU hV hs) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
end
