module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh

/-! Every fixed moment of an actual Gaussian cell amount is
controlled by its inverse volume and a polynomial cutoff cost.
The estimate is uniform over the whole temperature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable (d : Design) {p : ℕ} {ℓ M : ℝ}

def root (b : Length.Band) (ℓ M : ℝ) : Table :=
  fun i j σ => Grid.gaussian (XY.freeState b) d.k d.hk d.height ℓ M σ i j

def cost (p : ℕ) : ℝ := 96 * price (Grid.Window.standard d.k d.hk) d.k p

theorem cost_pos (p : ℕ) : 0 < d.cost p :=
  mul_pos (by norm_num) (price_pos _ d.hk p)

theorem root_test (b : Length.Band) (hℓ : 0 < ℓ) (hM : 1 ≤ M) (i j : Fin 3) :
    Contact.ScalarTest (box (Grid.Net.reach ℓ M)) (d.root b ℓ M i j) :=
  test (XY.freeState b) d.hk d.height hℓ hM i j

theorem root_lp (b : Length.Band) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (hp : 1 ≤ p) (i j : Fin 3) :
    lpNorm (d.root b ℓ M i j) p (XY.freeState b).toMeasure ≤
      d.cost p * ℓ⁻¹ ^ 3 * M ^ 24 := by
  let W := Grid.Window.standard d.k d.hk
  let H := Grid.heights d.k d.height
  let P := Grid.Net.plan W (XY.freeState b) H d.k ℓ M
  let X := P.scalars (XY.freeState b) ℓ M ((d.k:ℝ)^3)
  have hk : 1 ≤ (d.k:ℝ) := by linarith only [d.hk]
  obtain ⟨B,hB,h⟩ := valid W (XY.freeState b) H ℓ hk hM
  have hc (c : Part) : Continuous (X c) := (plan_entry h one_pos hB hM
    (by positivity : 0 < (d.k:ℝ)^3) (by linarith : 0 < ℓ)
    (roots W (XY.freeState b) H ℓ hk hM) c).1
  refine (tensor_lp b hp hc (scalar_lp W b H d.hk hℓ hM hp) i j).trans_eq ?_
  unfold cost W
  ring

theorem pitch_tendsto {a : ℕ → Spacing} (ha : Vanishing a) :
    Tendsto (fun k => d.pitch (a k)) atTop atTop :=
  (tendsto_reportScale_length d.hα d.hκ d.hδ).comp (meshRadius_tendsto ha)

theorem cutoff_one (a : Spacing) : 1 ≤ d.cutoff a := by
  unfold cutoff depth
  rw [reportScale_log]
  exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) d.hA

theorem amount_lp {a : ℕ → Spacing} (ha : Vanishing a) (hp : 1 ≤ p) :
    ∀ᶠ k in atTop, ∀ b i j, lpNorm (d.amount b (a k) i j) p (XY.freeState b).toMeasure ≤
      d.cost p * (d.pitch (a k))⁻¹ ^ 3 * d.cutoff (a k) ^ 24 := by
  filter_upwards [(d.pitch_tendsto ha).eventually_ge_atTop 4] with k hk b i j
  exact d.root_lp b hk (d.cutoff_one _) hp i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
