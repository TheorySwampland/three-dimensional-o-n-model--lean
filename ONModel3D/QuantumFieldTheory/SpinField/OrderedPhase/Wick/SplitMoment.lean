module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Moments
public import Mathlib.LinearAlgebra.Multilinear.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Products of moments on complementary sets of slots. The two subwords
carry independent multilinear maps. Their disjoint union restores the
original labels, including when either word is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open MeasureTheory

variable {N : ℕ+} {n : ℕ} {μ : FieldLaw N}

def blockMoment (μ : FieldLaw N) (s : Finset (Fin n)) (f : Fin n → SpinTest N) : ℝ :=
  ∫ ω, ∏ i ∈ s, ω (f i) ∂μ.toMeasure

theorem blockMoment_eq (μ : FieldLaw N) (s : Finset (Fin n)) (f : Fin n → SpinTest N) :
    blockMoment μ s f = mixedMoment μ (subword s f).test :=
  integral_congr_ae (ae_of_all _ fun ω => (subword_read s f ω).symm)

theorem blockMoment_congr (μ : FieldLaw N) (s : Finset (Fin n)) {f g : Fin n → SpinTest N}
    (hfg : ∀ i ∈ s, f i = g i) : blockMoment μ s f = blockMoment μ s g := by
  apply integral_congr_ae
  filter_upwards with ω
  exact Finset.prod_congr rfl fun i hi => congrArg ω (hfg i hi)

theorem blockMoment_pair (μ : FieldLaw N) (f : Fin n → SpinTest N) {i j : Fin n}
    (hij : i ≠ j) :
    blockMoment μ {i,j} f = ∫ ω, ω (f i) * ω (f j) ∂μ.toMeasure := by
  simp only [blockMoment, Finset.prod_pair hij]

theorem blockMoment_empty (μ : FieldLaw N) (f : Fin n → SpinTest N) :
    blockMoment μ ∅ f = 1 := by simp [blockMoment]

theorem blockMoment_univ (μ : FieldLaw N) (f : Fin n → SpinTest N) :
    blockMoment μ Finset.univ f = mixedMoment μ f := rfl

theorem MomentData.continuous_blockMoment (h : MomentData μ) (s : Finset (Fin n)) :
    Continuous (blockMoment μ s) := by
  have hc : Continuous (fun f : Fin n → SpinTest N =>
      fun i : Fin s.card => f (s.equivFin.symm i)) :=
    continuous_pi fun _ => continuous_apply _
  exact ((h.continuous s.card).comp hc).congr fun f => (blockMoment_eq μ s f).symm

/-- Multiply the two scalar moments after reindexing their combined slots. -/
def MomentData.splitMoment (h : MomentData μ) (s : Finset (Fin n)) :
    (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ :=
  let e : ↥(sᶜ) ≃ {i : Fin n // i ∉ s} := Equiv.subtypeEquivRight fun _ => Finset.mem_compl
  let j : Fin s.card ⊕ Fin (sᶜ).card ≃ Fin n :=
    (s.equivFin.symm.sumCongr ((sᶜ).equivFin.symm.trans e)).trans (Equiv.sumCompl (· ∈ s))
  (TensorProduct.lid ℝ ℝ).toLinearMap.compMultilinearMap
    (((h.vectorMoment s.card).domCoprod (h.vectorMoment (sᶜ).card)).domDomCongr j)

theorem MomentData.splitMoment_apply (h : MomentData μ) (s : Finset (Fin n))
    (f : Fin n → SpinTest N) :
    h.splitMoment s f = blockMoment μ s f * blockMoment μ sᶜ f := by
  rw [blockMoment_eq, blockMoment_eq]
  rfl

theorem MomentData.splitMoment_compl (h : MomentData μ) (s : Finset (Fin n)) :
    h.splitMoment sᶜ = h.splitMoment s := by
  apply MultilinearMap.ext
  intro f
  rw [h.splitMoment_apply, h.splitMoment_apply, compl_compl, mul_comm]

theorem MomentData.continuous_splitMoment (h : MomentData μ) (s : Finset (Fin n)) :
    Continuous (h.splitMoment s) :=
  ((h.continuous_blockMoment s).mul (h.continuous_blockMoment sᶜ)).congr
    fun f => (h.splitMoment_apply s f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
