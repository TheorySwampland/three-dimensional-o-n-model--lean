module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Split.Tensor
public import UniqueCFT.Entropy.TypeI.Transport
import all UniqueCFT.Entropy.TypeI.Corner

/-! The tensor identification gives actual matrix units for the
split, which can be pulled back to the physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open InnerProductSpace UniqueCFT.Entropy.TypeI TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H] {A B P Q : VonNeumannAlgebra H} {Ω : H}

theorem scalar_split (hP : ∀ a ∈ P, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)) :
    Nonempty (Split P Q) := by
  obtain ⟨I,⟨b⟩⟩ := Units.countable_basis H
  refine ⟨⟨I,matrixUnits b,?_,?_⟩⟩
  · intro a ha i j
    obtain ⟨c,rfl⟩ := hP a ha
    exact (Commute.one_left _).smul_left c
  · intro a ha
    cases isEmpty_or_nonempty I with
    | inl h =>
      have he : a = 0 := hilbert_basis_ext b (fun i => isEmptyElim i)
      rw [he]
      exact zero_mem _
    | inr h =>
      obtain ⟨j⟩ := h
      obtain ⟨c,rfl⟩ := matrixInvariant_scalar b j ha
      exact Q.toStarSubalgebra.smul_mem (one_mem Q) c

theorem nonempty_split (hΩ : ‖Ω‖ = 1) (e : H ≃ₗᵢ[ℂ] Product H)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ x, e (a (b x)) = rep a b (e x))
    (hP : P ≤ A) (hQ : Q.commutant ≤ B) :
    Nonempty (Split P Q) := by
  obtain ⟨I,⟨basis⟩⟩ := Units.countable_basis H
  have hI : Nonempty I := by
    by_contra hn
    let : IsEmpty I := ⟨fun i => hn ⟨i⟩⟩
    have he : (1 : H →L[ℂ] H) = 0 := hilbert_basis_ext basis (fun i => isEmptyElim i)
    have hzero : Ω = 0 := DFunLike.congr_fun he Ω
    rw [hzero,norm_zero] at hΩ
    exact zero_ne_one hΩ
  obtain ⟨j⟩ := hI
  let φ := e.symm.conjStarAlgEquiv.symm
  have hrep (a b : H →L[ℂ] H) (ha : a ∈ A) (hb : b ∈ B) : φ (a*b) = rep a b := by
    apply e.symm.conjStarAlgEquiv.injective
    change e.symm.conjStarAlgEquiv (φ (a*b)) = e.symm.conjStarAlgEquiv (rep a b)
    rw [show e.symm.conjStarAlgEquiv (φ (a*b)) = a*b from e.symm.conjStarAlgEquiv.apply_symm_apply _]
    ext x
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_symm]
    apply e.injective
    rw [e.apply_symm_apply]
    exact h _ ha _ hb x
  have hl (a : H →L[ℂ] H) (ha : a ∈ A) : φ a = rep a 1 := by
    simpa only [mul_one] using hrep a 1 ha (one_mem B)
  have hr (b : H →L[ℂ] H) (hb : b ∈ B) : φ b = rep 1 b := by
    simpa only [one_mul] using hrep 1 b (one_mem A) hb
  have hc (a b : H →L[ℂ] H) : Commute (rep a 1) (rep 1 b) := by
    simp only [Commute,SemiconjBy,rep_mul,one_mul,mul_one]
  let u := tensorUnits basis
  refine ⟨⟨I,u.move e.symm,?_,?_⟩⟩
  · intro a ha
    apply (u.invariant_move e.symm a).mpr
    change u.Invariant (φ a)
    rw [hl a (hP ha)]
    exact fun i j => hc a ((matrixUnits basis).e i j)
  · intro a ha
    have ha' : u.Invariant (φ a) := (u.invariant_move e.symm a).mp ha
    obtain ⟨c,he⟩ := tensorInvariant_first basis j ha'
    rw [← Q.commutant_commutant]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro b hb
    have hcb := hc c b
    rw [← he,← hr b (hQ hb)] at hcb
    apply φ.injective
    change φ (b*a) = φ (a*b)
    simpa only [map_mul] using hcb.symm.eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
