module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Bilinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contract the small two-copy area with a second ring. The scalar is measured by a fixed pair and may be transported without dividing by a conditional value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real TreeJet WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J O : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype O]
    {Q : Model Ω} {P : Kernel Ω I} {Y : Kernel Ω J} {T : Kernel Ω O}
    {k : ℕ} {r δ η M E B c : ℝ} {f : I → Direction} {u v : J → Direction}

variable {b : O → Direction} {z : Direction}

def along (v : J → Direction) (z : Direction) := fun i => z*v i

structure Level (Q : Model Ω) (Y : Kernel Ω J) (k : ℕ) (r B E : ℝ)
    (u v : J → Direction) (z : Direction) : Prop where
  first : ∀ i, testNorm k r (u i) ≤ B
  second : ∀ i, testNorm k r (v i) ≤ B
  near : testNorm k r (1-z) ≤ 1/2
  price : Q.fare Y k r (u-along v z) ≤ 6*B^3*E

omit [Fintype J] in
theorem at_point (hB : 0 ≤ B)
    (hu : ∀ i, testNorm k r (u i) ≤ B) (hv : ∀ i, testNorm k r (v i) ≤ B)
    {x y : Direction} (hx : testNorm k r (1-x) ≤ E) (hy : testNorm k r (y-z) ≤ E)
    (i : J) : testNorm k r ((u-along v z) i) ≤
      testNorm k r (u i*x-v i*y) + 2*B*E := by
  rw [show (u-along v z) i = (u i*x-v i*y) + (u i*(1-x)+v i*(y-z)) by
    rw [Pi.sub_apply,along]; ring]
  refine (map_add_le_add ..).trans (add_le_add le_rfl ?_)
  exact (map_add_le_add ..).trans ((add_le_add
    ((map_mul_le_mul ..).trans (mul_le_mul (hu i) hx (apply_nonneg ..) hB))
    ((map_mul_le_mul ..).trans (mul_le_mul (hv i) hy (apply_nonneg ..) hB))).trans_eq (by ring))

theorem level (h : Q.Faithful (Y.join T) k r δ η)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hη : η ≤ E) (he : 0 ≤ E) (hB : 1 ≤ B)
    (hu : ∀ i, testNorm k r (u i) ≤ B) (hv : ∀ i, testNorm k r (v i) ≤ B)
    (hb : ∀ o, testNorm k r (b o) ≤ B)
    (ha : Wedge.area Q Y k r u v ≤ E)
    (hx : testNorm k r (1-paired Q Y T v b) ≤ E)
    (hy : testNorm k r (paired Q Y T u b-z) ≤ E)
    (hz : testNorm k r (1-z) ≤ 1/2) :
    Level Q Y k r B E u v z := by
  have hp := zero_le_one.trans hB
  refine ⟨hu,hv,hz,?_⟩
  have ht := contract h hd hp hp hu hv hb
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (at_point hp hu hv hx hy i)
    (Q.charge_nonneg Y i)).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,Q.charge_total,one_mul]
  refine (add_le_add ht le_rfl).trans ?_
  have hv' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hp) (add_nonneg zero_le_one hd)
  have hb' := mul_le_mul_of_nonneg_right hd' (mul_nonneg he hp)
  have hh := mul_le_mul_of_nonneg_right hη (show 0 ≤ 2*B^2*B by positivity)
  have he' := mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by decide : 3 ≠ 0)) he
  linarith only [hv',hb',hh,he']

theorem Level.norm (h : Level Q Y k r B E u v z) : testNorm k r z ≤ 2 :=
  WordJet.Refine.close_bound (test_one ..).le h.near

theorem Level.residual (h : Level Q Y k r B E u v z) (i : J) :
    testNorm k r ((u-along v z) i) ≤ 3*B := by
  rw [Pi.sub_apply,along]
  exact (map_sub_le_add ..).trans ((add_le_add (h.first i)
    ((map_mul_le_mul ..).trans (mul_le_mul h.norm (h.second i) (apply_nonneg ..)
      (by norm_num)))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
