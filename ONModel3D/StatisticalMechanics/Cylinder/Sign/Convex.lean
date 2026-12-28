module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Table
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Walk
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Path
import Mathlib.Tactic

/-! All marked-path series satisfy the geometric midpoint inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem Middle.amgm {x y z : I → ℝ} (h : Middle x y z) (i j : I) :
    y i * y j ≤ (x i * x j + z i * z j) / 2 := by
  have ha : 0 ≤ x i * x j + z i * z j :=
    add_nonneg (mul_nonneg (h.left i) (h.left j)) (mul_nonneg (h.right i) (h.right j))
  have he : (y i * y j) ^ 2 = x i * x j * (z i * z j) := by
    rw [mul_pow, h.sq, h.sq]
    ring
  have hs : (y i * y j) ^ 2 ≤ ((x i * x j + z i * z j) / 2) ^ 2 := by
    linarith only [he, sq_nonneg (x i * x j - z i * z j)]
  exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq
    (abs_of_nonneg (div_nonneg ha two_pos.le)))

theorem table_cone (hA : ∀ i j, 0 ≤ A i j) : Cone (FixedCenter.Large.Sign.mass A) := by
  have hp {r : I → ℝ} (hr : 0 ≤ r) (i j) : 0 ≤ scale A r i j :=
    mul_nonneg (hA i j) (mul_nonneg (hr i) (hr j))
  refine ⟨FixedCenter.Large.Sign.continuous_mass,
    fun _ => (FixedCenter.Large.Sign.mass_pos _).le, ?_, ?_⟩
  · intro x y hx hxy
    rw [mass_scale A x, mass_scale A y]
    exact table_mono (hp hx) (fun i j => mul_le_mul_of_nonneg_left
      (mul_le_mul (hxy i) (hxy j) (hx j) ((hx i).trans (hxy i))) (hA i j)) 1
  intro x y z h
  rw [mass_scale A x, mass_scale A y, mass_scale A z]
  refine table_triple (hp h.mid) (fun i j => ?_) 1
  simp only [scale, ← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.amgm i j) (hA i j)

omit [Fintype I] [DecidableEq I] in
theorem extend_nonneg {x : I → ℝ} (hx : 0 ≤ x) : 0 ≤ extend x := by
  rintro (_ | i)
  exacts [zero_le_one, hx i]

omit [Fintype I] [DecidableEq I] in
theorem extend_mono {x y : I → ℝ} (h : x ≤ y) : extend x ≤ extend y := by
  rintro (_ | i)
  exacts [le_rfl, h i]

theorem mass_cone (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i) : Cone (mass A c) := by
  have ht := table_cone (ghost_nonneg hA hc)
  refine ⟨continuous_mass, fun _ => (mass_pos _).le, ?_, ?_⟩
  · intro x y hx h
    rw [mass, mass, FixedCenter.Large.Sign.partition_eq, FixedCenter.Large.Sign.partition_eq]
    exact ht.mono (extend_nonneg hx) (extend_mono h)
  intro x y z h
  simp only [mass, FixedCenter.Large.Sign.partition_eq]
  refine ht.middle ⟨extend_nonneg h.left, extend_nonneg h.mid, extend_nonneg h.right, ?_⟩
  rintro (_ | i)
  · simp [extend]
  exact h.sq i

theorem first_cone (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i)
    (i : I) : Cone (first A c i) := by
  rw [first_path hs]
  exact Cone.path hA (fun k => (mass_cone hA hc).mul (hc k)) i

theorem entry_cone (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i)
    (i j : I) : Cone (entry A c i j) := by
  rw [entry_path hs]
  exact Cone.path hA (fun k => (first_cone hs hA hc j).mul (hc k)) i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
