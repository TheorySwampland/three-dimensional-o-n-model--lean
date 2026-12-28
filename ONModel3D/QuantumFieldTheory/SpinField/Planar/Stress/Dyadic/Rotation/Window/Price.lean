module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Box

/-! # A common exponential bound with explicit order dependence -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Insertion Real

variable {p C N : ℝ} {n : ℕ}

/-- The threshold is independent of the arity and the angle. -/
structure Large (p C N : ℝ) : Prop where
  base : 100 ≤ N
  cost : C ≤ N
  mass : radialMass (2*p) ≤ N
  mass' : radialMass (2*(2*p)) ≤ N

theorem large_eventually (p C : ℝ) : ∀ᶠ N in (atTop : Filter ℝ), Large p C N := by
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop C,
    eventually_ge_atTop (radialMass (2*p)), eventually_ge_atTop (radialMass (2*(2*p)))]
    with N a b c d
  exact ⟨a,b,c,d⟩

def budget (N : ℝ) : ℝ := exp (40 * N^2)

theorem budget_pos (N : ℝ) : 0 < budget N := exp_pos _

namespace Large

theorem exp_large (h : Large p C N) : 100 ≤ exp N :=
  by linarith only [h.base, add_one_le_exp N]

private theorem row_le (h : Large p C N) :
    rowCost (2*p) 1 (cube (exp N)) ≤ (exp N)^5 := by
  have he := h.exp_large
  have hn : N ≤ exp N := by linarith only [add_one_le_exp N]
  have hu : exp N ≤ exp N ^ 3 := le_self_pow₀ (by linarith) (by decide)
  simp only [rowCost, cube_mass (exp_pos N).le, Real.one_rpow, mul_one, one_mul]
  calc
    _ ≤ 26 * exp N ^ 3 := by linarith only [h.mass, h.mass', hn, hu]
    _ ≤ exp N ^ 2 * exp N ^ 3 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

private theorem power (h : Large p C N) (hn : (n:ℝ) ≤ 2*N)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ exp N ^ 20) : a ^ n ≤ budget N := by
  have hN : 0 ≤ N := (by norm_num : (0:ℝ) ≤ 100).trans h.base
  refine (pow_le_pow_left₀ ha ha' n).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, budget, Real.exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hn hN]

theorem square_le (h : Large p C N) (hC : 0 < C) (hp : 0 < p) (hu : p < 3/4)
    (hn : (n:ℝ) ≤ 2*N) :
    ((((n:ℝ)+1)*(C+1))^2 * (2*(n:ℝ)+4) *
      (((n:ℝ)+2)*rowCost (2*p) 1 (cube (exp N))))^n ≤ budget N := by
  have hr := (rowControl (Δ := 2*p) (by linarith) (by linarith)
    (cube_finite (exp N)) one_pos).nonneg
  have he := h.exp_large
  have ht : 2*(n:ℝ)+4 ≤ exp N ^ 2 := by nlinarith [add_one_le_exp N]
  have hc : C+1 ≤ exp N ^ 2 := by nlinarith [add_one_le_exp N, h.cost]
  apply h.power hn (by positivity)
  calc
    _ ≤ (exp N ^ 2 * exp N ^ 2)^2 * exp N ^ 2 * (exp N ^ 2 * exp N ^ 5) := by
      have h₁ : (n:ℝ)+1 ≤ exp N ^ 2 := by linarith
      have h₂ : (n:ℝ)+2 ≤ exp N ^ 2 := by linarith
      gcongr
      exact h.row_le
    _ = exp N ^ 17 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

theorem weight_le (h : Large p C N) (hn : (n:ℝ) ≤ 2*N) : exp N ^ n ≤ budget N :=
  h.power hn (exp_pos _).le (le_self_pow₀ (by linarith [h.exp_large]) (by decide))

theorem region_le (h : Large p C N) (hn : (n:ℝ) ≤ 2*N) :
    volume.real (region n (exp N)) ≤ budget N := by
  rw [region_mass n (exp_pos N).le]
  apply h.power hn (by positivity)
  calc
    _ ≤ (exp N ^ 2) ^ 3 := by gcongr; nlinarith [h.exp_large]
    _ = exp N ^ 6 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith [h.exp_large]) (by decide)

theorem union_le (h : Large p C N) (hn : (n:ℝ) ≤ 2*N) :
    2 * ((n:ℝ)^2 * ((4*exp N)^3)^n) ≤ budget N := by
  have he := h.exp_large
  have ht : (n:ℝ) ≤ exp N ^ 2 := by nlinarith [add_one_le_exp N]
  have h₁ : 2 ≤ exp N := by linarith
  have h₂ : 4 * exp N ≤ exp N ^ 2 := by nlinarith
  calc
    _ ≤ exp N * ((exp N ^ 2)^2 * ((exp N ^ 2)^3)^n) := by gcongr
    _ ≤ budget N := by
      simp only [← Real.exp_natCast_mul, ← Real.exp_add, budget, Real.exp_le_exp]
      push_cast
      have hN : 0 ≤ N := (by norm_num : (0:ℝ) ≤ 100).trans h.base
      nlinarith [mul_le_mul_of_nonneg_right hn hN, h.base]

theorem plane_cost (h : Large p C N) :
    budget N * (budget N * exp (-(N^8))) +
      2 * (budget N * (budget N * exp (-(N^6)/2))) ≤ exp (-(N^6)/4) := by
  have hN : 100 ≤ N := h.base
  have h₁ : 1 ≤ N := by linarith
  have he : exp (-(N^8)) ≤ exp (-(N^6)/2) := by
    apply Real.exp_le_exp.mpr
    have hx := pow_le_pow_right₀ h₁ (show 6 ≤ 8 by decide)
    linarith [show 0 ≤ N^6 by positivity]
  have hb := budget_pos N
  calc
    _ ≤ 3 * (budget N * (budget N * exp (-(N^6)/2))) := by
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hb.le) hb.le]
    _ ≤ exp 2 * (budget N * (budget N * exp (-(N^6)/2))) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 2]) (by positivity)
    _ ≤ _ := by
      rw [budget, ← exp_add, ← exp_add, ← exp_add, Real.exp_le_exp]
      have hq : (100:ℝ)^4 ≤ N^4 := pow_le_pow_left₀ (by norm_num) hN _
      linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg N), one_le_pow₀ h₁ (n := 2)]

theorem total_cost (h : Large p C N) :
    3 * exp (-(N^6)/4) ≤ exp (-(N^5)) := by
  have hN := h.base
  refine (mul_le_mul_of_nonneg_right (show 3 ≤ exp 2 by linarith [add_one_le_exp 2])
    (exp_pos _).le).trans ?_
  rw [← exp_add, Real.exp_le_exp]
  have h₁ : 1 ≤ N := by linarith
  linarith only [mul_le_mul_of_nonneg_right hN (show 0 ≤ N^5 by positivity),
    one_le_pow₀ h₁ (n := 5)]

end Large

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
