module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Cone
import Mathlib.Tactic

/-! Monotonicity and midpoint control of the ferromagnetic sign sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open FixedCenter.Large.Sign (Positive energy spread spread_mono spread_add
  spread_const_mul switch)

variable [Fintype I] [DecidableEq I] {A B C : I → I → ℝ}

theorem table_mono (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (x : I → ℝ) :
    FixedCenter.Large.Sign.mass A x ≤ FixedCenter.Large.Sign.mass B x := by
  let J := fun i j => B i j - A i j
  have hp : 0 ≤ spread (fun y => energy J y * Real.exp (energy A y)) x :=
    ((Positive.exp_energy hA).energy_mul (fun i j => sub_nonneg.mpr (hAB i j))).nonneg
  refine (le_add_of_nonneg_left hp).trans ?_
  rw [FixedCenter.Large.Sign.mass, FixedCenter.Large.Sign.mass, ← spread_add]
  refine spread_mono fun ε => ?_
  let y := switch ε x
  have he : energy B y = energy J y + energy A y := by
    simp only [J, energy, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [he, Real.exp_add]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (energy J y)) (Real.exp_pos (energy A y)).le

theorem table_triple (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, B i j ≤ (A i j + C i j) / 2) (x : I → ℝ) :
    Triple (FixedCenter.Large.Sign.mass A x) (FixedCenter.Large.Sign.mass B x)
      (FixedCenter.Large.Sign.mass C x) := by
  intro u v hu hv
  let J := fun i j => (A i j + C i j) / 2
  refine (mul_le_mul_of_nonneg_left (table_mono hB h x) (by positivity : 0 ≤ 2 * u * v)).trans ?_
  simp only [FixedCenter.Large.Sign.mass, ← spread_const_mul, ← spread_add]
  refine spread_mono fun ε => ?_
  let y := switch ε x
  have he : energy J y = energy A y / 2 + energy C y / 2 := by
    simp only [J, energy, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  change 2*u*v * Real.exp (energy J y) ≤ _
  rw [he, Real.exp_add]
  have hu' : Real.exp (energy A y) = Real.exp (energy A y / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hv' : Real.exp (energy C y) = Real.exp (energy C y / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [hu', hv']
  linarith only [sq_nonneg (u * Real.exp (energy A y / 2) - v * Real.exp (energy C y / 2))]

/-- Absorb the amplitudes in the coupling table. -/
def scale (A : I → I → ℝ) (x : I → ℝ) (i j : I) := A i j * (x i * x j)

theorem mass_scale (A : I → I → ℝ) (x : I → ℝ) :
    FixedCenter.Large.Sign.mass A x = FixedCenter.Large.Sign.mass (scale A x) 1 := by
  simp only [FixedCenter.Large.Sign.mass, spread]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun ε _ => ?_)
  exact congrArg Real.exp (congrArg (· / 2) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by simp only [scale, switch, Pi.one_apply]; ring))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
