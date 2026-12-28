module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Score

/-!
# Hermitian trials read from the joint moments

Each term specifies one ordered local word and one complex coefficient.
Its formal adjoint is included with the conjugate coefficient. Finite
sums describe exactly the real comparison space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom Complex ClosedSubmodule
open scoped InnerProductSpace ComplexConjugate

structure Trial (D : Set (Point 2)) where
  word : Word 2 (Fin 2)
  inside : JointField.IsLocalWord D word
  weight : ℂ

namespace Trial

variable {D : Set (Point 2)} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)} {n : ℕ}

def vector (J : JointField 2 E (Fin 2)) (u : Trial D) :=
  u.weight • J.vector u.word + conj u.weight • J.vector (J.starWord u.word)

def polynomial (J : JointField 2 E (Fin 2)) (u : Fin n → Trial D) :=
  ∑ i, vector J (u i)

theorem polynomial_mem (u : Fin n → Trial D) :
    polynomial J u ∈ Submodule.span ℝ (trials J D) :=
  Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨(u i).word, (u i).inside, (u i).weight, rfl⟩

theorem polynomial_of_mem {y : E} (hy : y ∈ Submodule.span ℝ (trials J D)) :
    ∃ n : ℕ, ∃ u : Fin n → Trial D, y = polynomial J u := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, c, rfl⟩ := hy
    exact ⟨1, fun _ => ⟨w,hw,c⟩, by simp [polynomial, vector]⟩
  | zero => exact ⟨0, Fin.elim0, by simp [polynomial]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨m, u, rfl⟩ := ha
    obtain ⟨n, v, rfl⟩ := hb
    exact ⟨m+n, Fin.append u v, by simp [polynomial, Fin.sum_univ_add]⟩
  | smul r _ _ ha =>
    obtain ⟨m, u, rfl⟩ := ha
    refine ⟨m, fun i => {u i with weight := r * (u i).weight}, ?_⟩
    simp only [polynomial, vector, ← Complex.coe_smul, Finset.smul_sum, smul_add,
      ← mul_smul, map_mul, conj_ofReal]

def overlap (W : JointDistribution 2 (Fin 2)) (f : RealTest) (u : Trial D) :=
  u.weight * pairing W [(0, JointField.complexify f)] u.word +
    conj u.weight * pairing W [(0, JointField.complexify f)] (reverseAdjoint u.word)

def gram (W : JointDistribution 2 (Fin 2)) (u v : Trial D) :=
  conj u.weight * (v.weight * pairing W u.word v.word +
    conj v.weight * pairing W u.word (reverseAdjoint v.word)) +
  u.weight * (v.weight * pairing W (reverseAdjoint u.word) v.word +
    conj v.weight * pairing W (reverseAdjoint u.word) (reverseAdjoint v.word))

def value (W : JointDistribution 2 (Fin 2)) (f : RealTest) (u : Fin n → Trial D) :=
  2 * (∑ i, overlap W f (u i)).im - (∑ i, ∑ j, gram W (u i) (u j)).re

variable (hr : J.IsRegular) (had : ∀ a, J.adjoint a = a) (hw : J.Represents W)

include had in
private theorem reversed (u : Word 2 (Fin 2)) : J.starWord u = reverseAdjoint u := by
  simp only [JointField.starWord, reverseAdjoint, had]
  rfl

include hr had hw

theorem overlap_eq (f : RealTest) (u : Trial D) :
    ⟪leg J 0 f, vector J u⟫_ℂ = overlap W f u := by
  have he : leg J 0 f = J.vector [(0, JointField.complexify f)] := by
    simp only [leg, field, JointField.vector, JointField.word, List.map_singleton,
      List.prod_singleton]
  rw [he, vector, reversed had, inner_add_right, inner_smul_right, inner_smul_right,
    ← Reeh.pairing_vector hr had hw, ← Reeh.pairing_vector hr had hw]
  rfl

theorem gram_eq (u v : Trial D) : ⟪vector J u, vector J v⟫_ℂ = gram W u v := by
  have he (w) : ⟪J.vector w, vector J v⟫_ℂ =
      v.weight * pairing W w v.word + conj v.weight * pairing W w (reverseAdjoint v.word) := by
    rw [vector, reversed had, inner_add_right, inner_smul_right, inner_smul_right,
      ← Reeh.pairing_vector hr had hw, ← Reeh.pairing_vector hr had hw]
  rw [vector, reversed had, inner_add_left, inner_smul_left, inner_smul_left,
    starRingEnd_self_apply, he, he, gram]

theorem value_eq (f : RealTest) (u : Fin n → Trial D) :
    score (I • leg J 0 f) (polynomial J u) = value W f u := by
  rw [score, inner_real_eq_re_inner, inner_smul_left, ← real_inner_self_eq_norm_sq,
    inner_real_eq_re_inner, conj_I, neg_mul, neg_re, I_mul_re, neg_neg]
  unfold polynomial
  rw [sum_inner]
  simp only [inner_sum, overlap_eq hr had hw, gram_eq hr had hw, value]

end Trial
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
