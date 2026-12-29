module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Report

/-! Separate the private letters in different cells. Multiplying by a signed
score at one fine location affects just the corresponding output factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

open UniqueCFT.Report Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def readout (P : I → J → Law A) (L : (J → A) → Law A) (x : I → A) (w : I → J → A) :=
  (∏ i, (Law.array (P i)).mass (w i)) * ∏ i, (L (w i)).mass (x i)

theorem independent (P : I → J → Law A) (L : (J → A) → Law A) (x : I → A) :
    ∑ w, readout P L x w = ∏ i, ((Law.array (P i)).bind L).mass (x i) := by
  simp only [Law.bind_mass,Law.mean]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun w _ => (prod_mul_distrib ..).symm

theorem signed_one (P : I → J → Law A) (L : (J → A) → Law A) (x : I → A)
    (i : I) (j : J) (v : A → ℝ) :
    (∑ w : I → J → A, v (w i j) / (P i j).mass (w i j) * readout P L x w) =
      (∑ y : J → A, ((∏ k ∈ univ.erase j, (P i k).mass (y k)) * v (y j)) *
        (L y).mass (x i)) *
        ∏ l ∈ univ.erase i, ((Law.array (P l)).bind L).mass (x l) := by
  let a (l : I) (y : J → A) :=
    (if l = i then v (y j) / (P l j).mass (y j) else 1) *
      ((Law.array (P l)).mass y * (L y).mass (x l))
  have he (w : I → J → A) : (v (w i j) / (P i j).mass (w i j)) * readout P L x w =
      ∏ l, a l (w l) := by
    simp only [a,prod_mul_distrib,readout]
    simp
  simp_rw [he]
  rw [← Fintype.prod_sum,← mul_prod_erase _ _ (mem_univ i)]
  refine congrArg₂ (· * ·) (sum_congr rfl fun y _ => ?_) (prod_congr rfl fun l hl => ?_)
  · dsimp only [a]
    rw [ite_eq_left rfl]
    change _ * ((∏ k,(P i k).mass (y k)) * _) = _
    rw [← mul_prod_erase _ _ (mem_univ j),← mul_assoc,← mul_assoc,
      div_mul_cancel₀ _ ((P i j).positive _).ne',mul_comm (v _)]
  simp only [a,ite_eq_right (mem_erase.mp hl).1,one_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push
end
