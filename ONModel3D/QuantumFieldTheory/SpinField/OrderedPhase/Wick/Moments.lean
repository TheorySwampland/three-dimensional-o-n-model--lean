module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Word
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction

/-! Multilinearity is taken before integration. The direction in each
slot and the spatial test are independent variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

variable {N : ℕ+} {μ : FieldLaw N} {n : ℕ}

def evaluationProduct (n : ℕ) (ω : Field N) : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compLinearMap
    (fun _ : Fin n => ω.toLinearMap)

theorem evaluationProduct_apply (ω : Field N) (f : Fin n → SpinTest N) :
    evaluationProduct n ω f = ∏ i, ω (f i) := rfl

def MomentData.vectorMoment (h : MomentData μ) (n : ℕ) :
    (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ where
  toFun := mixedMoment μ
  map_update_add' := by
    intro _ f i u v
    refine Eq.trans ?_ (integral_add (h.integrable n (Function.update f i u))
      (h.integrable n (Function.update f i v)))
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      (evaluationProduct n ω).map_update_add f i u v)
  map_update_smul' := by
    intro _ f i c u
    refine Eq.trans ?_ (integral_smul c (fun ω : Field N => ∏ j, ω (Function.update f i u j)))
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      (evaluationProduct n ω).map_update_smul f i c u)

theorem MomentData.vectorMoment_apply (h : MomentData μ) (f : Fin n → SpinTest N) :
    h.vectorMoment n f = mixedMoment μ f := rfl

def readings (a : Fin n → SpinSpace N) (f : Fin n → RealTest) (i : Fin n) : SpinTest N :=
  directionTest (a i) (f i)

def MomentData.moment (h : MomentData μ) (a : Fin n → SpinSpace N) :
    (Fin n → RealTest) →ₘₗ[ℝ] ℝ :=
  (h.vectorMoment n).compLinearMap fun i => (directionTest (a i)).toLinearMap

theorem MomentData.moment_apply (h : MomentData μ) (a : Fin n → SpinSpace N)
    (f : Fin n → RealTest) : h.moment a f = mixedMoment μ (readings a f) := rfl

theorem MomentData.continuous_moment (h : MomentData μ) (a : Fin n → SpinSpace N) :
    Continuous (h.moment a) :=
  (h.continuous n).comp (continuous_pi fun i =>
    (directionTest (a i)).continuous.comp (continuous_apply i))

def subword (s : Finset (Fin n)) (f : Fin n → SpinTest N) : Word N :=
  ⟨s.card,fun i => f (s.equivFin.symm i)⟩

theorem subword_read (s : Finset (Fin n)) (f : Fin n → SpinTest N) (ω : Field N) :
    (subword s f).read ω = ∏ i ∈ s, ω (f i) := by
  rw [Finset.prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  exact Fintype.prod_equiv s.equivFin.symm _ _ (fun _ => rfl)

theorem MomentData.integrable_finset (h : MomentData μ) (s : Finset (Fin n))
    (f : Fin n → SpinTest N) : Integrable (fun ω : Field N => ∏ i ∈ s, ω (f i)) μ.toMeasure := by
  simp_rw [← subword_read]
  exact h.integrable _ _

theorem MomentData.integrable_finset_sq (h : MomentData μ) (s : Finset (Fin n))
    (f : Fin n → SpinTest N) :
    Integrable (fun ω : Field N => (∏ i ∈ s, ω (f i))^2) μ.toMeasure := by
  let g := (subword s f).test
  simp_rw [← subword_read,Word.read]
  simpa only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,← sq] using
    h.integrable _ (Fin.append g g)

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
