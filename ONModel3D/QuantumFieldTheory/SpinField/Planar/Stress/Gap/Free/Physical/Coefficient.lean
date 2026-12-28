module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Exterior

/-!
# Locally bounded exterior norms

The scalar factor controlling the entire word is the exterior
vector norm multiplied by the weights of the exterior spins. Both
extend continuously to the center of the inner ball.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

variable {a : Fin m → Space} {i : Fin m}

def square (l : Fin m → Fin 2) (i : Fin m) (y : P.carrier) (a : Fin m → Space) : ℝ :=
  let r := F.mirror ∘ letters F l i y
  let q := flip ∘ tail i a
  F.kernel (m+m) (Fin.append r (F.mirror ∘ r)) (Fin.append q (flip ∘ q))

theorem square_eq (l : Fin m → Fin 2) (y : P.carrier) (ha : Exterior i a) :
    square F l i y a = ‖vector F (outerRow F l y ha)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,inner_vector]
  rfl

theorem continuous_square (l : Fin m → Fin 2) (y : P.carrier)
    (ha : Exterior i a) (hp : ∀ j, a j ≠ -p₀) : ContinuousAt (square F l i y) a := by
  let r := outerRow F l y ha
  have h := smooth_reflected i hp
  exact (F.joint.analytic (Fin.append r.letter (F.mirror ∘ r.letter))
    (joint r r)).continuousAt.comp
      (f := fun t => Fin.append (flip ∘ tail i t) (flip ∘ flip ∘ tail i t))
      (smooth_join h h).continuousAt

def coefficient (l : Fin m → Fin 2) (i : Fin m) (y : P.carrier) (a : Fin m → Space) : ℝ :=
  Motion.weights p₀ Δ a / scale Δ (a i).ofLp * Real.sqrt (square F l i y a)

theorem continuous_coefficient (l : Fin m → Fin 2) (y : P.carrier)
    (ha : Exterior i a) (hp : ∀ j, a j ≠ -p₀) : ContinuousAt (coefficient F l i y) a := by
  have hs (j : Fin m) :
      ContinuousAt (fun b : Fin m → Space => scale Δ (b j).ofLp) a :=
    (smooth_scale Δ (v := (a j).ofLp) (hp j)).continuousAt.comp
      (f := fun b : Fin m → Space => (b j).ofLp) (g := scale Δ)
      (smooth_project j).continuous.continuousAt
  have hw : ContinuousAt (Motion.weights p₀ Δ) a :=
    tendsto_finsetProd Finset.univ (fun j _ => (hs j).tendsto)
  exact (hw.div (hs i) (scale_pos Δ (v := (a i).ofLp) (hp i)).ne').mul
    (continuous_square F l y ha hp).sqrt

theorem coefficient_near (l : Fin m → Fin 2) (y : P.carrier)
    (ha : Exterior i a) (hp : ∀ j, a j ≠ -p₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b in 𝓝 a, coefficient F l i y b ≤ C := by
  refine ⟨|coefficient F l i y a|+1,by positivity,?_⟩
  exact (continuous_coefficient F l y ha hp).tendsto.eventually_le_const
    (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
