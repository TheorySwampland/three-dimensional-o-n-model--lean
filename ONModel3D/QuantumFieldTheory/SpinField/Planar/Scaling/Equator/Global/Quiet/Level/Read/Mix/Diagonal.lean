module

public import UniqueCFT.Entropy.WordFinite
import Mathlib.Analysis.Matrix.Spectrum

/-! A common spectrum for the sum of two vector states on a matrix
factor. Vectors and weights need no normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix

open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : VonNeumannAlgebra H} {x y u v : H}
    {m n : ℕ} {R : Spectrum A (Fin m)} {S : Spectrum A (Fin n)}

def mass (S : Spectrum A (Fin n)) (x y : H) (j : Fin n) :=
  S.weights x j + S.weights y j

def Paired (S : Spectrum A (Fin n)) (x y : H) : Prop :=
  ∀ a ∈ A, expect x a + expect y a = S.mix (mass S x y) a

theorem mass_nonneg (S : Spectrum A (Fin n)) (x y : H) (j : Fin n) :
    0 ≤ mass S x y j :=
  add_nonneg ((S.ray j).weight_nonneg x) ((S.ray j).weight_nonneg y)

theorem Paired.symm (h : Paired S x y) : Paired S y x := by
  intro a ha
  have he : mass S y x = mass S x y := funext fun _ => add_comm _ _
  rw [he,add_comm]
  exact h _ ha

theorem weights_sum (S : Spectrum A (Fin n)) (x : H) :
    ∑ i, S.weights x i = ‖x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Spectrum.weights,← Ray.expect_eq,← map_sum,S.total]
  simp [expect_apply,inner_self_eq_norm_sq_to_K]

theorem mass_sum (S : Spectrum A (Fin n)) (x y : H) :
    ∑ j, mass S x y j = ‖x‖^2 + ‖y‖^2 := by
  simp only [mass,Finset.sum_add_distrib,weights_sum]

/-- The same unnormalized state on the factor has the same diagonal
in any fixed chart. -/
theorem mass_eq (S : Spectrum A (Fin n)) (he : ∀ a ∈ A,
    expect x a + expect y a = expect u a + expect v a) :
    mass S x y = mass S u v := by
  funext j
  apply Complex.ofReal_injective
  simp only [mass,Complex.ofReal_add,Spectrum.weights,← Ray.expect_eq]
  exact he _ (S.ray j).mem

theorem Paired.congr (h : Paired S x y) (he : ∀ a ∈ A,
    expect x a + expect y a = expect u a + expect v a) : Paired S u v := by
  intro a ha
  rw [← he a ha,← mass_eq S he,h _ ha]

private theorem paired_chart (e : Chart A n) (x y : H) :
    ∃ f : Chart A n, Paired f.spectrum x y := by
  let h := (e.density_hermitian x).add (e.density_hermitian y)
  let U := h.eigenvectorUnitary
  let V := Unitary.conjStarAlgAut ℂ _ U
  let f : Chart A n := V.trans e
  have hx (a : Matrix (Fin n) (Fin n) ℂ) :
      expect x (f.rep a) + expect y (f.rep a) = ∑ i, (h.eigenvalues i : ℂ) * a i i := by
    have hd := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    change expect x (e.rep (Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary a)) +
      expect y (e.rep (Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary a)) = _
    rw [e.density_trace,e.density_trace,← Matrix.trace_add,← Matrix.add_mul,
      Unitary.conjStarAlgAut_apply,← mul_assoc,Matrix.trace_mul_cycle,← mul_assoc,hd]
    simp [Matrix.trace]
  have hw (i : Fin n) : (mass f.spectrum x y i : ℂ) = (h.eigenvalues i : ℂ) := by
    rw [mass,Complex.ofReal_add,Spectrum.weights,Spectrum.weights,← Ray.expect_eq,← Ray.expect_eq]
    change expect x (f.rep (Matrix.single i i 1)) + expect y (f.rep (Matrix.single i i 1)) = _
    rw [hx]
    simp [Matrix.single_apply]
  refine ⟨f,?_⟩
  intro a ha
  obtain ⟨b,hb⟩ := f.surjective ⟨a,ha⟩
  have he : f.rep b = a := congrArg (fun z : A.toStarSubalgebra => z.val) hb
  rw [← he,hx,Spectrum.mix_apply]
  simp only [hw,f.coeff]

theorem paired (ha : Factor A) (x y : H) : ∃ n, ∃ S : Spectrum A (Fin n), Paired S x y := by
  obtain ⟨n,_,⟨e⟩⟩ := ha
  obtain ⟨f,hf⟩ := paired_chart e x y
  exact ⟨n,f.spectrum,hf⟩

/-- Each overlap is the incoming mass times an ordinary transition
probability. The probabilities in this orientation sum to one in a column. -/
theorem overlap_weight (hr : R.Diagonal x) (S : Spectrum A (Fin n)) (i : Fin m) (j : Fin n) :
    R.overlap S x i j = R.weights x i * R.weights (S.ray j).vector i := by
  have he : (R.ray i).coeff (S.ray j).p = (S.ray j).coeff (R.ray i).p := by
    simpa only [mul_one,one_mul] using
      (R.ray i).exchange (S.ray j) (show (1 : H →L[ℂ] H) ∈ A from one_mem A)
  apply Complex.ofReal_injective
  rw [← hr.overlap_eq S,hr.left i (S.ray j).mem,he,Complex.ofReal_mul,Ray.coeff,Ray.expect_eq]
  rfl

theorem overlap_sum (hr : R.Diagonal x) (S : Spectrum A (Fin n)) :
    ∑ i, ∑ j, R.overlap S x i j = ‖x‖^2 := by
  simp only [hr.row S,weights_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix
end
