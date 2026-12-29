module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Single.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Estimate all the primary and auxiliary slots at once. The choice
of a charge ratio is common to the two colors and to all slots. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory StatisticalMechanics Filter
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (Pin)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart

variable {ν : State} {α H C M ξ : ℝ}
    {I J : Type} [Fintype I] [Fintype J]

theorem masked_square (a : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (hM : 0 < M) (hξ : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ {E : Type} [Fintype E] {l : ℕ}
      {P Q : Sensor (E × Tag.Bits) 0 l} {z ρ d : ℝ},
      1 ≤ l → |Stair.multiplier ν m l z| ≤ 2 →
      Tag.Aligned l P.read → Tag.Aligned l Q.read →
      (∀ i, Residual ν α l (Tag.average P i - ρ • Tag.average Q i) (M*d)) →
        (∫ σ, ‖Mask.vector ψ f g m z P 0 σ - ρ • Mask.vector ψ f g m z Q 0 σ‖^2
          ∂(freeCube (reference (combine m l))).toMeasure) ≤ ξ*d^2 := by
  let N : ℝ := Fintype.card (Normalize.Slot (Option I × Fin 2) J)
  let η := ξ / ((N+1)*M^2)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hu : 0 < (N+1)*M^2 := by positivity
  have he : 0 < η := div_pos hξ hu
  have hbound (d : ℝ) : N * (η * (M*d)^2) ≤ ξ*d^2 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg he.le (sq_nonneg (M*d)))).trans_eq ?_
    rw [show (N+1)*(η*(M*d)^2) = η*((N+1)*M^2)*d^2 by ring]
    exact congrArg (· *d^2) (div_mul_cancel₀ ξ hu.ne')
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  filter_upwards [coarse_square a hH hp W he] with m hm
  intro E _ l P Q z ρ d hl hz hP hQ hres
  have hx : Continuous (Mask.vector ψ f g m z P 0) :=
    Noise.average_continuous hP.vector.continuous ..
  have hy : Continuous (Mask.vector ψ f g m z Q 0) :=
    Noise.average_continuous hQ.vector.continuous ..
  refine (Stair.Single.integral_le
    (hx.sub ((continuous_const (y := ρ)).smul hy)) ?_).trans (hbound d)
  intro k
  let w := Mask.coefficient m (Tag.menu ψ f) g k
  have hb (i) (hi : i ∈ box m) : |w i| ≤ W/(width m:ℝ)^3 := by
    have hu' := hw m k i hi
    unfold w Mask.coefficient Mask.weight
    split
    · exact (by rw [abs_zero]; exact (abs_nonneg _).trans hu')
    exact hu'
  let j := Stair.color J (Prod.snd : Option I × Fin 2 → Fin 2) k
  change (∫ σ, (Mask.vector ψ f g m z P 0 σ k - ρ * Mask.vector ψ f g m z Q 0 σ k)^2
    ∂(freeCube (reference (combine m l))).toMeasure) ≤ η * (M*d)^2
  simp only [Mask.vector,Noise.average,
    show center 0 (combine m l) 0 = 0 by simp [center],← coarse_sub]
  exact hm hl hz (hres j) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
