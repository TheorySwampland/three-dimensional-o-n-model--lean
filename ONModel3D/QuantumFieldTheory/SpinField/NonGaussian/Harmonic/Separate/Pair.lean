module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Separate.Contact

/-! Discharge the four local inputs of the background induction, with both marks charged exactly when both endpoint dipoles are present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Separate

open MeasureTheory Threshold Dipole
open Dipole.Label (Far)
open Qualification (amplitude amplitude_pos)
open Mirror (Edge Kind Decay character)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y a b : ι → Site} {V : ι → ι → ℝ} {i j : ι}
    {r L : ℕ} {B C U K : ℝ}

omit [DecidableEq ι] in
theorem pair (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hL : 3 ≤ L)
    (hK : 0 < K) (hB : 0 < B) (hd : Decay ν r (L*r) B K)
    (hxy : ∀ i, Edge r (x i) (y i)) (hp : ∀ i, twoPoint ν (x i - y i) = axial ν r)
    (hsep : ∀ i j, i ≠ j → Far ((L+2)*r) (x i) (x j))
    (hv : Row.Small (contact K r x))
    (hb : ∀ i, (b i = x i ∧ a i = y i) ∨ (b i = y i ∧ a i = x i)) :
    Row.Pair ν b a (contact K r x) (axial ν r) B := by
  have he := Close.orient hxy hb
  have hg := axial_pos hν r
  refine ⟨hν,hv,hg,hB,?_,?_,?_,?_,?_⟩
  · intro i
    rcases hb i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂,hp]
    rw [h₁,h₂,← neg_sub,twoPoint_neg hν,hp]
  · intro i j hij u v hu hw
    have h := compare hν hr hL hK hB hd (hsep i j hij) (he.either hu) (he.either hw.symm)
      (e := false) (f := false) (s := u) (t := v) (by rfl) (by rfl)
    rw [Mirror.character_same,Mirror.character_same,corr_dipole hν] at h
    simp only [Mirror.unit,Bool.false_eq_true,ite_false,one_mul] at h
    linarith only [h,mul_nonneg hg.le (hv.nonneg i j)]
  · intro i j hij v hw
    have h := compare hν hr hL hK hB hd (hsep i j hij) (he.left _) (he.either hw.symm)
      (e := true) (f := false) (s := a i) (t := v) (he.join _) (by rfl)
    rw [Mirror.character_same] at h
    rw [Row.leg,Row.shortLeg,show evaluation (b i) / evaluation (a i) * evaluation (b i) =
      character (b i) (a i) by rw [character,sq,div_mul_eq_mul_div]]
    simp only [Mirror.unit,Bool.false_eq_true,ite_false,ite_true,mul_one] at h
    linarith only [h,mul_nonneg (mul_pos hg hB).le (hv.nonneg i j)]
  · intro i j hij u hu
    have h := compare hν hr hL hK hB hd (hsep i j hij) (he.either hu) (he.right _)
      (e := false) (f := true) (s := u) (t := b j) (by rfl) (he.join j).symm
    have h₁ : Row.shortLeg b a j * evaluation u / evaluation (a j) =
        character u u / character (a j) (b j) := by
      rw [Mirror.character_same,character,sq,Row.shortLeg]
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel
    rw [Row.leg,h₁]
    simp only [Mirror.unit,Bool.false_eq_true,ite_false,ite_true,one_mul] at h
    linarith only [h,mul_nonneg (mul_pos hg hB).le (hv.nonneg i j)]
  intro i j hij
  have h := compare hν hr hL hK hB hd (hsep i j hij) (he.left _) (he.right _)
    (e := true) (f := true) (s := a i) (t := b j) (he.join i) (he.join j).symm
  have h₁ : Row.shortLeg b a i * Row.shortLeg b a j * evaluation (b i) / evaluation (a j) =
      character (b i) (a i) / character (a j) (b j) := by
    unfold character Row.shortLeg
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,sq]
    abel
  rw [Row.leg,h₁]
  exact h.trans_eq (by simp only [Mirror.unit,ite_true]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Separate
end
