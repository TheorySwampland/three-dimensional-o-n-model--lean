module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.IntermediateUnits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Split.Tensor
import Mathlib.Basic.Denumerable
import Mathlib.Tactic.Linarith

/-! A spatial tensor identification gives an approximable intermediate algebra. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Set UniformSpace TopologicalSpace InnerProductSpace
open UniqueCFT.Entropy UniqueCFT.Entropy.TypeI UniqueCFT.Entropy.PulseWord.Algebra
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def tensorSwap : Product H ≃ₗᵢ[ℂ] Product H :=
  (TensorProduct.commIsometry ℂ H H).toLinearEquiv.extendOfIsometry
    Completion.toComplL.toLinearMap Completion.toComplL.toLinearMap
    Completion.denseRange_coe Completion.denseRange_coe (fun _ => by simp)

omit [CompleteSpace H] in
private theorem tensorSwap_pair (x y : H) : tensorSwap (pair x y) = pair y x := by
  exact LinearEquiv.extendOfIsometry_eq (TensorProduct.commIsometry ℂ H H).toLinearEquiv
    Completion.toComplL.toLinearMap Completion.toComplL.toLinearMap
    Completion.denseRange_coe Completion.denseRange_coe (fun _ => by simp) (x ⊗ₜ[ℂ] y)

omit [CompleteSpace H] in
private theorem tensorSwap_rep (a b : H →L[ℂ] H) (z : Product H) :
    tensorSwap (rep a b z) = rep b a (tensorSwap z) := by
  have he : tensorSwap.toLinearIsometry.toContinuousLinearMap.comp (rep a b) =
      (rep b a).comp tensorSwap.toLinearIsometry.toContinuousLinearMap := by
    apply ext_rep
    intro x y
    simp only [ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,rep_pair,tensorSwap_pair]
  exact DFunLike.congr_fun he z

private theorem countable_index [SeparableSpace H] :
    ∃ I : Type, Countable I ∧ Nonempty (HilbertBasis I ℂ H) := by
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ H
  have hp : (0 : ℝ) < 1/3 := by norm_num
  choose n hn using fun j => (denseRange_denseSeq H).exists_dist_lt (b j) hp
  have hi : Function.Injective n := by
    intro i j he
    by_contra hij
    have h' := hn j
    rw [← he] at h'
    have hdist := dist_triangle_right (b i) (b j) (denseSeq H (n i))
    have hn' := norm_inner_le_norm (𝕜 := ℂ) (b i) (b i - b j)
    rw [inner_sub_right,b.orthonormal.2 hij,sub_zero,inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i] at hn'
    have hlow : 1 ≤ dist (b i) (b j) := by simpa [dist_eq_norm] using hn'
    linarith only [hdist,hlow,hn i,h']
  exact ⟨range n,inferInstance,⟨b.reindex (Equiv.ofInjective n hi)⟩⟩

variable {A B P Q : VonNeumannAlgebra H}

private theorem tensor_units_between {I : Type} (b : HilbertBasis I ℂ H) (j : I)
    (e : H ≃ₗᵢ[ℂ] Product H)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ x, e (a (b x)) = rep b a (e x))
    (hP : P ≤ A) (hQ : Q.commutant ≤ B) :
    P ≤ unitAlgebra ((tensorUnits b).move e.symm) ∧
      unitAlgebra ((tensorUnits b).move e.symm) ≤ Q := by
  let u := tensorUnits b
  let v := u.move e.symm
  let φ := e.symm.conjStarAlgEquiv.symm
  have hrep (a b : H →L[ℂ] H) (ha : a ∈ A) (hb : b ∈ B) : φ (a*b) = rep b a := by
    apply e.symm.conjStarAlgEquiv.injective
    change e.symm.conjStarAlgEquiv (φ (a*b)) = e.symm.conjStarAlgEquiv (rep b a)
    rw [show e.symm.conjStarAlgEquiv (φ (a*b)) = a*b from e.symm.conjStarAlgEquiv.apply_symm_apply _]
    ext x
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_symm]
    apply e.injective
    rw [e.apply_symm_apply]
    exact h _ ha _ hb x
  have hl (a : H →L[ℂ] H) (ha : a ∈ A) : φ a = rep 1 a := by
    simpa only [mul_one] using hrep a 1 ha (one_mem B)
  have hr (b : H →L[ℂ] H) (hb : b ∈ B) : φ b = rep b 1 := by
    simpa only [one_mul] using hrep 1 b (one_mem A) hb
  have hc (c d : H →L[ℂ] H) : Commute (rep c 1) (rep 1 d) := by
    simp only [Commute,SemiconjBy,rep_mul,one_mul,mul_one]
  constructor
  · intro a ha
    rw [← (unitAlgebra v).commutant_commutant]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro x hx
    obtain ⟨c,he⟩ := tensorInvariant_first b j
      ((u.invariant_move e.symm x).mp ((unitAlgebra_dual v x).mp hx))
    apply φ.injective
    rw [map_mul,map_mul]
    change φ x * φ a = φ a * φ x
    rw [show φ x = rep c 1 from he,hl a (hP ha)]
    exact (hc c a).eq
  · apply unitAlgebra_le
    intro i k
    rw [← Q.commutant_commutant]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro x hx
    apply φ.injective
    have he : φ (v.e i k) = rep 1 ((matrixUnits b).e i k) :=
      e.symm.conjStarAlgEquiv.symm_apply_apply _
    rw [map_mul,map_mul]
    change φ x * φ (v.e i k) = φ (v.e i k) * φ x
    rw [he,hr x (hQ hx)]
    exact (hc x ((matrixUnits b).e i k)).eq

theorem approximable_split [SeparableSpace H] [Nontrivial H]
    (e : H ≃ₗᵢ[ℂ] Product H)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ x, e (a (b x)) = rep a b (e x))
    (hP : P ≤ A) (hQ : Q.commutant ≤ B) :
    ∃ S : VonNeumannAlgebra H, P ≤ S ∧ S ≤ Q ∧ Approximable S := by
  classical
  let v := e.trans tensorSwap
  have hv : ∀ a ∈ A, ∀ b ∈ B, ∀ x, v (a (b x)) = rep b a (v x) := by
    intro a ha b hb x
    change tensorSwap (e (a (b x))) = rep b a (tensorSwap (e x))
    rw [h a ha b hb x,tensorSwap_rep]
  obtain ⟨I,hCount,⟨b⟩⟩ := countable_index (H := H)
  let : Countable I := hCount
  have hI : Nonempty I := by
    by_contra hn
    let : IsEmpty I := ⟨fun i => hn ⟨i⟩⟩
    have he : (1 : H →L[ℂ] H) = 0 := hilbert_basis_ext b (fun i => isEmptyElim i)
    exact one_ne_zero he
  let : Nonempty I := hI
  rcases finite_or_infinite I with hfin | hinf
  · let : Finite I := hfin
    let : Fintype I := Fintype.ofFinite I
    let u := (tensorUnits b).move v.symm
    obtain ⟨hleft,hright⟩ := tensor_units_between b hI.some v hv hP hQ
    exact ⟨unitAlgebra u,hleft,hright,unitAlgebra_finite u⟩
  · let : Infinite I := hinf
    let r : I ≃ ℕ := nonempty_equiv_of_countable.some
    let b' := b.reindex r
    let u := (tensorUnits b').move v.symm
    obtain ⟨hleft,hright⟩ := tensor_units_between b' 0 v hv hP hQ
    exact ⟨unitAlgebra u,hleft,hright,unitAlgebra_countable u⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
