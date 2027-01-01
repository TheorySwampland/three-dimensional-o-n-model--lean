module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Residue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Eliminate all rounding residues with the positive branch of the common two-point normalization. No division by a moving residue is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real TreeJet WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J O : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype O]
    {Q : Model Ω} {P : Kernel Ω I} {Y : Kernel Ω J} {T : Kernel Ω O}
    {k : ℕ} {r δ η M E B c : ℝ} {f : I → Direction} {u v : J → Direction}

variable {z : Direction}

theorem Level.align (h : Level Q Y k r B E u v z) (hB : 1 ≤ B) (he : 0 ≤ E)
    (hz : testNorm k r (z-1) ≤ 10*(50*B^4*E)) :
    Q.fare Y k r (u-v) ≤ 506*B^5*E := by
  have hp := zero_le_one.trans hB
  have hh (i) : testNorm k r ((u-v) i) ≤
      testNorm k r ((u-along v z) i) + 10*(50*B^4*E)*B := by
    rw [show (u-v) i = (u-along v z) i + (z-1)*v i by
      simp only [Pi.sub_apply,along]; ring]
    exact (map_add_le_add ..).trans (add_le_add le_rfl ((map_mul_le_mul ..).trans
      (mul_le_mul hz (h.second i) (apply_nonneg ..) (by positivity))))
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i)
    (Q.charge_nonneg Y i)).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,Q.charge_total,one_mul]
  refine (add_le_add h.price le_rfl).trans ?_
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (show 3 ≤ 5 by decide)) he
  linarith only [hu]

variable {D : Type} {a b d : D} {F Z : D → Direction}

theorem align (hB : 1 ≤ B) (he : 0 ≤ E)
    (h : Level Q Y k r B E u v (F a))
    (hz : ∀ i, testNorm k r (1-F i) ≤ 1/2)
    (hm : ∀ i, testNorm k r (F i * F i - Z i) ≤ 50*B^4*E)
    (hs : ∀ i, testNorm k r (Z i - Z b) ≤ E)
    (hx : testNorm k r (F b*F d-1) ≤ 50*B^4*E) :
    Q.fare Y k r (u-v) ≤ 506*B^5*E := by
  have hh : E ≤ 50*B^4*E := le_mul_of_one_le_left he
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB))
  have hv : testNorm k r (1-1) ≤ 1/2 := by rw [sub_self,map_zero]; norm_num
  have ht : testNorm k r (1*1-F b*F d) ≤ 50*B^4*E := by
    rw [one_mul,← neg_sub,map_neg_eq_map]; exact hx
  exact h.align hB he (WordJet.Refine.calibrate (test_one k r).le (test_double k r) b d
    hz hv hm (fun i => (hs i).trans hh) ht a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
