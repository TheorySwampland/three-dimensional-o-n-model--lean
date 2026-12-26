module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Cube
public import ONModel3D.StatisticalMechanics.Susceptibility.Prism.Time

/-! Reindexing the dyadic torus as a cube with one time axis and a periodic
square section. The site fields and the oriented bonds are both preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle

open MeasureTheory PhaseDiagram
open LeeYang (prior projection)
open FixedCenter.Large (prismMap twist uniform)
open FixedCenter.Large.Cylinder (integral_reindex)
open LayerBridge.Capacity (exchange)
open Stiffness.Slab (Plate act)
open Pressure (cubePartition)

variable {N : ℕ+}

/-- The leading component is the time coordinate. -/
def chart (k : ℕ) : DyadicTorus k ≃ ZMod (2^(k+2)) × Plate (2^(k+2)) where
  toFun x := (x 0, x 1, x 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

theorem chart_target (k : ℕ) (x : DyadicTorus k) (d : Fin 3) :
    chart k (FixedCenter.Large.target (dyadicProjection k) (x,d)) =
      FixedCenter.Large.target (prismMap (2^(k+2)) (2^(k+2))) (chart k x, d) := rfl

theorem chart_twist (β : ℝ) (i j : Fin N) (t : ℝ) (k : ℕ)
    (σ : ZMod (2^(k+2)) × Plate (2^(k+2)) → Spin N) :
    twist Prod.fst (FixedCenter.Large.target (dyadicProjection k)) (fun _ => β) i j
        (fun e => t * uniform e) (σ ∘ chart k) =
      twist Prod.fst (FixedCenter.Large.target (prismMap (2^(k+2)) (2^(k+2)))) (fun _ => β)
        i j (fun e => t * uniform e) σ := by
  let e := (chart k).prodCongr (Equiv.refl (Fin 3))
  rw [twist, twist, ← e.sum_comp, ← e.sum_comp]
  rfl

theorem chart_act (β : ℝ) (i : Fin N) (h : ℝ) (k : ℕ)
    (σ : ZMod (2^(k+2)) × Plate (2^(k+2)) → Spin N) :
    act i Prod.fst (FixedCenter.Large.target (dyadicProjection k))
        (fun _ => β) (fun _ => h) (σ ∘ chart k) =
      act i Prod.fst (FixedCenter.Large.target (prismMap (2^(k+2)) (2^(k+2))))
        (fun _ => β) (fun _ => h) σ := by
  let e := (chart k).prodCongr (Equiv.refl (Fin 3))
  rw [act, act, exchange, exchange, projection, projection, ← e.sum_comp, ← (chart k).sum_comp]
  rfl

/-- The real part of a cubic integral in product coordinates. -/
def periodic (β : ℝ) (i j : Fin N) (h t : ℝ) (M : ℕ) [NeZero M] : ℝ :=
  (∫ σ, Complex.exp (twist Prod.fst (FixedCenter.Large.target (prismMap M M))
      (fun _ => β) i j (fun e => t * uniform e) σ) *
    (Real.exp (act i Prod.fst (FixedCenter.Large.target (prismMap M M))
      (fun _ => β) (fun _ => h) σ) : ℂ) ∂prior (ZMod M × Plate M) N).re

theorem cube_periodic (β : ℝ) (i j : Fin N) (h t : ℝ) (k : ℕ) :
    cubePartition β i j h t k = periodic β i j h t (2^(k+2)) := by
  rw [cubePartition, ← integral_reindex (chart k)]
  simp only [chart_twist, chart_act]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle
end
