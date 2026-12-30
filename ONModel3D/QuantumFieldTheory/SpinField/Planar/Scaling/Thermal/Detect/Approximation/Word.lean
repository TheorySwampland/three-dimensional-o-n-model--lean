module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Weight

/-! A polynomial in finitely many magnetic sums on the large cube has fixed
complexity. The weights are bounded in the normalization of the cube, but
they need not vanish near its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory
open Fold (Word polynomial scale)
open Report (Expansion.const Expansion.add Expansion.mono Expansion.word_mul)
open Displacement.Approximation (Values Poly)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {n m r : ℕ} {C : ℝ}

theorem mul_field (hX : X ∈ polynomial ν n r) {w : Site → ℝ} (i : Fin 2)
    (hw : ∀ x, |w x| ≤ ((n+1:ℕ):ℝ) / scale ν (3*r)) :
    X * Signal.field (box (3*r)) w i ∈ polynomial ν (n+1) r := by
  obtain ⟨k,hk,a,A,ha,hA,rfl⟩ := hX
  refine ⟨k,hk.trans (Nat.le_succ n),a,fun j => A j * Signal.field (box (3*r)) w i,
    fun j => (ha j).trans (Nat.cast_le.mpr (Nat.le_succ n)),
    fun j => Expansion.word_mul (hA j) hw,?_⟩
  simp only [Finset.sum_mul,smul_mul_assoc]

/-- The values of finitely many magnetic sums. -/
def values (r : ℕ) (w : Fin m → Site → ℝ) (c : Fin m → Fin 2) (σ : SpinConfiguration 2) :
    Values m := fun j => Signal.field (box (3*r)) (w j) (c j) σ

theorem defined (C : ℝ) (p : Poly m) : ∃ n : ℕ,
    ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (w : Fin m → Site → ℝ)
      (c : Fin m → Fin 2), (∀ j x, |w j x| ≤ C / scale ν (3*r)) →
      (fun σ => MvPolynomial.eval (values r w c σ) p) ∈ polynomial ν n r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n,hn⟩ := exists_nat_gt |a|
    refine ⟨n+1,fun ν r w c _ => ?_⟩
    simp only [MvPolynomial.eval_C]
    exact Expansion.const (hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))) (by omega)
  | add p q hp hq =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨l,hl⟩ := hq
    refine ⟨n+l,fun ν r w c hw => ?_⟩
    simp only [map_add]
    exact Expansion.add (hn ν r w c hw) (hl ν r w c hw)
  | mul_X p i hp =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨l,hl⟩ := exists_nat_gt C
    refine ⟨n+l+1,fun ν r w c hw => ?_⟩
    simp only [map_mul,MvPolynomial.eval_X]
    refine mul_field (Expansion.mono (hn ν r w c hw) (Nat.le_add_right n l)) (c i) fun x => ?_
    exact (hw i x).trans (div_le_div_of_nonneg_right
      (hl.le.trans (Nat.cast_le.mpr (by omega))) (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation
end
