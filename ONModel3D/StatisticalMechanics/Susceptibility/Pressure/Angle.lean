module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Cube
public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus

/-! Evaluate the twisted partition in the zero-field ensemble by conditional angular integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure

open MeasureTheory Filter PhaseDiagram
open FixedCenter.Large (prismMap twist uniform action)
open FixedCenter.Large.Charge (plane layerKernel level cycle sectionLevel)
open Stiffness.Slab (Plate fieldPotential)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {M n : ℕ}

open FixedCenter.Large
open Stiffness.Slab (act act_eq_energy)
open LeeYang (prior projection)
variable {k r : ℕ}

def ratio (β : ℝ) (i j : Fin N) (h t : ℝ) (k : ℕ) :=
  Plane.localRatio i j Prod.fst (FixedCenter.Large.target (dyadicProjection k))
    (fun _ => β) (fun _ => h) (fun e => t * uniform e)

def energy (β : ℝ) (i : Fin N) (h : ℝ) (k : ℕ) :=
  act i Prod.fst (FixedCenter.Large.target (dyadicProjection k)) (fun _ => β) (fun _ => h)

theorem energy_eq (β : ℝ) (i : Fin N) (h : ℝ) (k : ℕ) (σ : DyadicTorus k → Spin N) :
    energy β i h k σ = action β (dyadicProjection k) σ + h * ∑ x, (σ x).val i := by
  rw [Plane.action_eq,energy,act,projection,Finset.mul_sum]

theorem integral_ratio (hβ : 0 ≤ β) (hij : i ≠ j) (hh : 0 ≤ h) (t : ℝ) (k : ℕ) :
    cubePartition β i j h t k =
      ∫ σ, ratio β i j h t k σ * Real.exp (energy β i h k σ) ∂prior (DyadicTorus k) N := by
  have ht := Plane.integral_twist (u := Prod.fst)
    (v := FixedCenter.Large.target (dyadicProjection k)) hij (fun _ => hβ) (fun _ => hh)
    (Plane.visible_zero hij) continuous_const (fun e => t * uniform e)
    (F := fun _ => 1) continuous_const fun _ _ => rfl
  simp only [mul_one] at ht
  rw [cubePartition,energy,act_eq_energy,ht]
  simp only [ratio,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]

theorem cube_zero (β : ℝ) (i j : Fin N) (k : ℕ) :
    cubePartition β i j 0 0 k = torusPartition N β (dyadicProjection k) := by
  have hz : energy β i 0 k = action β (dyadicProjection k) := by
    ext σ
    simp [energy_eq]
  unfold energy at hz
  rw [cubePartition,hz]
  simp only [zero_mul,twist,Real.cosh_zero,Real.sinh_zero,sub_self,
    Complex.ofReal_zero,add_zero,mul_zero,Finset.sum_const_zero,
    Complex.exp_zero,one_mul,integral_complex_ofReal,Complex.ofReal_re]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure
end
