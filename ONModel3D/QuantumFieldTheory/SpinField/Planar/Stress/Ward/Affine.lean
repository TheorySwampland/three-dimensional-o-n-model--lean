module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Limit

/-! Constant and first moments of the local flux determine the Ward action. The
second absolute moment controls every higher-order term of the smooth velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open Critical.Interaction QFTInfra.CFT
open StressTensor.IsingIII.WardCharge (action motion_eq_sum)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (divergence)
local notation "axisSlot" => StressTensor.IsingIII.WardCharge.direction

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- Translation and first moments at one magnetic point, with no velocity test. -/
structure AffineLimit (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ) : Prop where
  shift : ∀ n (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3),
    ShellLimit (translation G l i b) (fun y => fderiv ℝ (K n l) y (axisSlot i b))
  first : ∀ n (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3),
    ShellLimit (affine G l i a b) (fun y => if a = b then Δ/3 * K n l y else 0)

/-- A sufficient bound on the first omitted term of the local velocity. -/
def QuadraticLimit (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3), ShellLimit (quadratic G l i b) 0

/-- One Cartesian component of the infinitesimal action at one point. -/
def componentAction (Δ : ℝ) (S : Config 2 n → ℝ) (i : Fin n) (b : Fin 3)
    (u : RealTest) (y : Config 2 n) : ℝ :=
  u (y i) * fderiv ℝ S y (axisSlot i b) + wardPartial ℝ b u (y i) * (Δ/3 * S y)

theorem sum_componentAction (Δ : ℝ) (S : Config 2 n → ℝ) (v : Fin 3 → RealTest)
    (y : Config 2 n) :
    ∑ i : Fin n, ∑ b : Fin 3, componentAction Δ S i b (v b) y = action Δ v S y := by
  have he (x : Point 2) : divergence v x = ∑ b : Fin 3, wardPartial ℝ b (v b) x := by
    rw [divergence, sum_apply]
    rfl
  rw [action, motion_eq_sum]
  simp only [componentAction, he, map_sum, map_smul, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

theorem AffineLimit.mode_limit (ha : AffineLimit G K Δ) (hq : QuadraticLimit G)
    (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3)
    (u : RealTest) :
    ShellLimit (fun k y => mode G l k y i b u) (componentAction Δ (K n l) i b u) := by
  have h₁ := (ha.shift _ l i b).mul_left (u.continuous.comp (continuous_apply i))
  have h₂ := ShellLimit.sum fun a : Fin 3 => (ha.first _ l i a b).mul_left
    ((wardPartial ℝ a u).continuous.comp (continuous_apply i))
  have h₃ := (hq _ l i b).dominated_zero (H := fun k y => mode G l k y i b (rest u (y i)))
    (show 0 ≤ SchwartzMap.seminorm ℝ 0 2 u from apply_nonneg _ _)
    (fun _ _ h => mode_rest_bound hg h l i b u)
  refine ((h₁.add h₂).add h₃).congr (fun _ _ h => (mode_taylor hg h l i b u).symm) ?_
  intro y _
  simp [componentAction, mul_ite]

theorem AffineLimit.boundary_limit (ha : AffineLimit G K Δ) (hq : QuadraticLimit G)
    (hg : G.IsConformal (fun _ => Δ)) : HasBoundaryLimit G K Δ := by
  intro m l v _
  have hs := ShellLimit.sum fun i : Fin m =>
    ShellLimit.sum fun b : Fin 3 => ha.mode_limit hq hg l i b (v b)
  have he : ShellLimit (charge G l v) (action Δ v (K m l)) :=
    hs.congr (fun _ _ h => (charge_eq_sum hg h l v).symm)
      (fun y _ => sum_componentAction Δ (K m l) v y)
  exact ⟨he.point, he.bound⟩

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
