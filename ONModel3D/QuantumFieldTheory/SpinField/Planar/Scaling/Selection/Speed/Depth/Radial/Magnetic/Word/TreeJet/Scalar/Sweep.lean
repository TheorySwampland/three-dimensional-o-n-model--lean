module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Actual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lift the ordinary conditional observation and the template correction as one real linear operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J κ : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype κ]
    {k n : ℕ} {r q δ ε η M K : ℝ}
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction}

namespace Scalar

def sweep (Q : Model Ω) (T : Kernel Ω J) (P : Kernel Ω I)
    (gate : κ → κ → ℝ) (inside : κ → J → ℝ)
    (row : κ → (I → ℝ) → ℝ) (v : I → ℝ) (y : J) :=
  Q.average T P v y - ∑ i, (∑ j, gate i j * row j v) * inside i y

def original (Q : Model Ω) (T : Kernel Ω J) (P : Kernel Ω I)
    (gate : κ → κ → ℝ) (inside : κ → J → ℝ)
    (row : κ → Direction) (f : I → Direction) (y : J) :=
  Q.plain T P f y - ∑ i, (∑ j, C (gate i j) * row j) * C (inside i y)

theorem observe_const (r : ℝ) (a : ℝ) (f : Direction) (n : ℕ) :
    observe n r (C a * f) = a * observe n r f := by
  change r^n * coeff n (C a * f) = a * (r^n * coeff n f)
  rw [coeff_C_mul,mul_left_comm]

end Scalar

namespace Scalar

theorem slice_original (gate : κ → κ → ℝ) (inside : κ → J → ℝ)
    (row : κ → (I → ℝ) → ℝ) (b : κ → Direction)
    (h : ∀ i n, observe n r (b i) = row i (slice r f n)) (n : ℕ) :
    slice r (original Q T P gate inside b f) n =
      sweep Q T P gate inside row (slice r f n) := by
  funext y
  simp only [slice,original,sweep,Model.plain,Model.average,map_sub,map_sum,observe_const]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  rw [mul_comm,observe_const,map_sum,mul_comm]
  simp only [observe_const,h]

theorem slice_mean {O : Type} [Fintype O] (W : Kernel Ω O)
    (v : O → ℝ) (n : ℕ) :
    observe n r (Q.mean (W.join P) (fun a => C (v a.1) * f a.2)) =
      ∑ a, Q.charge (W.join P) a * (v a.1 * slice r f n a.2) := by
  simp only [Model.mean,map_sum,observe_const,slice]

end Scalar

namespace Scalar

theorem product_error {a b x y : Direction} {A B u v : ℝ}
    (ha : testNorm k r a ≤ A) (hy : testNorm k r y ≤ B)
    (hx : testNorm k r (x-y) ≤ u) (hb : testNorm k r (a-b) ≤ v) :
    testNorm k r (a*x-b*y) ≤ A*u+v*B := by
  rw [show a*x-b*y = a*(x-y)+(a-b)*y by ring]
  exact (map_add_le_add _ _ _).trans
    (add_le_add ((map_mul_le_mul _ _ _).trans
      (mul_le_mul ha hx (apply_nonneg ..) ((apply_nonneg ..).trans ha)))
      ((map_mul_le_mul _ _ _).trans
        (mul_le_mul hb hy (apply_nonneg ..) ((apply_nonneg ..).trans hb))))

theorem double_error {a b x y z w : Direction} {A B u v : ℝ}
    (ha : testNorm k r a ≤ A) (hx : testNorm k r x ≤ A)
    (hy : testNorm k r y ≤ A) (hw : testNorm k r w ≤ B)
    (hab : testNorm k r (a-b) ≤ u) (hxy : testNorm k r (x-y) ≤ u)
    (hzw : testNorm k r (z-w) ≤ v) :
    testNorm k r ((a*z)*x-(b*w)*y) ≤ A^2*v+2*A*u*B := by
  have hn := (apply_nonneg ..).trans ha
  rw [mul_right_comm a,mul_right_comm b]
  exact (product_error ((map_mul_le_mul _ _ _).trans (mul_le_mul ha hx (apply_nonneg ..) hn))
    hw hzw (product_error ha hy hxy hab)).trans_eq (by ring)

def discrepancy (κ : Type) [Fintype κ] (A u B v : ℝ) :=
  Fintype.card κ*(Fintype.card κ*(A^2*v+2*A*u*B))

end Scalar

namespace Scalar

structure Perturbation (k : ℕ) (r M δ : ℝ)
    (gate : κ → κ → ℝ) (inside : κ → J → ℝ)
    (H : κ → κ → Direction) (F : κ → J → Direction) : Prop where
  fixed : ∀ i j, testNorm k r (H i j) ≤ M
  first : ∀ i y, testNorm k r (F i y) ≤ M
  actual : ∀ i y, |inside i y| ≤ M
  inverse : ∀ i j, testNorm k r (H i j-C (gate i j)) ≤ δ
  template : ∀ i y, testNorm k r (F i y-C (inside i y)) ≤ δ

variable {gate : κ → κ → ℝ} {inside : κ → J → ℝ}
    {H : κ → κ → Direction} {F : κ → J → Direction}
    {a b : κ → Direction} {B v : ℝ}

def part (H : κ → κ → Direction) (F : κ → J → Direction)
    (a : κ → Direction) (y : J) :=
  ∑ i, (∑ j, H i j * a j) * F i y

private theorem uniform_sum {v : ℝ} {f : κ → ℝ} (h : ∀ i, f i ≤ v) :
    ∑ i, f i ≤ Fintype.card κ * v :=
  (sum_le_sum fun i _ => h i).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

omit [Fintype J] in
theorem Perturbation.adjust (h : Perturbation k r M δ gate inside H F)
    (hb : ∀ i, testNorm k r (b i) ≤ B) (he : ∀ i, testNorm k r (a i-b i) ≤ v)
    (y : J) :
    testNorm k r (part H F a y -
      part (fun i j => C (gate i j)) (fun i j => C (inside i j)) b y) ≤
      discrepancy κ M δ B v := by
  unfold part discrepancy
  rw [← sum_sub_distrib]
  have hx (i) : testNorm k r (C (inside i y)) ≤ M := by
    simpa only [testNorm,radius_C,realNorm_eq] using h.actual i y
  refine (map_sum_le_sum ..).trans ?_
  refine uniform_sum fun i => ?_
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  exact (map_sum_le_sum ..).trans (uniform_sum fun j =>
    double_error (h.fixed i j) (h.first i y) (hx i) (hb j) (h.inverse i j)
      (h.template i y) (he j))

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
