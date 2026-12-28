module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Density
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! A simultaneous orthogonal change of the hidden spins and the two report colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory


open StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {ν : Law} {T : Table I}

local notation "Group" => (SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
local notation "Noise" => (I × Fin 2 → ℝ)

private theorem likelihood_formula (T : Table I) (y : Noise) (σ : SpinConfiguration 2) :
    likelihood T.signal y σ = Real.exp (-(∑ i, ‖colors y i -
      colors (table T.signal σ) i‖ ^ 2) / 2) := by
  simp only [likelihood, Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq]
  rfl

omit [Fintype I] in
private theorem score_formula (T : Table I) (y : Noise) (i : I) (a : Axis)
    (σ : SpinConfiguration 2) :
    score T.signal T.velocity y i a σ =
      ⟪(WithLp.toLp 2 fun j => T.velocity i a j σ),
        colors y i - colors (table T.signal σ) i⟫_ℝ := rfl

omit [Fintype I] in
theorem colors_signal_rotate (O : Group)
    (hS : ∀ i σ, (WithLp.toLp 2 fun j => T.signal (i,j) (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.signal (i,j) σ)) (i : I) (σ : SpinConfiguration 2) :
    colors (table T.signal (rotateConfig O σ)) i = O (colors (table T.signal σ) i) := hS i σ

theorem likelihood_turn (O : Group)
    (hS : ∀ i σ, (WithLp.toLp 2 fun j => T.signal (i,j) (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.signal (i,j) σ)) (y : Noise) (σ : SpinConfiguration 2) :
    likelihood T.signal (turn I O y) (rotateConfig O σ) = likelihood T.signal y σ := by
  simp only [likelihood_formula, colors_signal_rotate O hS, colors_turn, ← map_sub, O.norm_map]

theorem score_turn (O : Group)
    (hS : ∀ i σ, (WithLp.toLp 2 fun j => T.signal (i,j) (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.signal (i,j) σ))
    (hV : ∀ i a σ, (WithLp.toLp 2 fun j => T.velocity i a j (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.velocity i a j σ)) (y : Noise) (i : I) (a : Axis) (σ : SpinConfiguration 2) :
    score T.signal T.velocity (turn I O y) i a (rotateConfig O σ) =
      score T.signal T.velocity y i a σ := by
  rw [score_formula, score_formula, colors_signal_rotate O hS, colors_turn, hV, ← map_sub]
  exact O.inner_map_map _ _

theorem report_turn (O : Group)
    (hS : ∀ i σ, (WithLp.toLp 2 fun j => T.signal (i,j) (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.signal (i,j) σ)) (σ : SpinConfiguration 2) (ξ : Noise) :
    Mesh.Grid.report T (rotateConfig O σ) (turn I O ξ) =
      turn I O (Mesh.Grid.report T σ ξ) := by
  funext u
  have he : colors (Mesh.Grid.report T σ ξ) u.1 =
      colors (table T.signal σ) u.1 + colors ξ u.1 := rfl
  change colors (table T.signal (rotateConfig O σ)) u.1 u.2 +
    colors (turn I O ξ) u.1 u.2 = colors (turn I O (Mesh.Grid.report T σ ξ)) u.1 u.2
  rw [colors_signal_rotate O hS, colors_turn, colors_turn, he, map_add]
  rfl

theorem posterior_turn (hν : IsFreeBoundaryState betaChi ν) (O : Group)
    (hS : ∀ i σ, (WithLp.toLp 2 fun j => T.signal (i,j) (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.signal (i,j) σ)) (y : Noise) {X Y : Observable}
    (hX : ∀ σ, Y (rotateConfig O σ) = X σ) :
    posterior ν T.signal (turn I O y) Y = posterior ν T.signal y X := by
  have hp : MeasurePreserving (rotateConfig O) ν.toMeasure ν.toMeasure :=
    (Threshold.reflected hν).2.1 O
  have he (g : Observable) := hp.integral_comp (rotateConfig O).measurableEmbedding g
  unfold posterior
  rw [← he (fun σ => Y σ * likelihood T.signal (turn I O y) σ),
    ← he (likelihood T.signal (turn I O y))]
  simp only [hX, likelihood_turn O hS]

theorem mixed_turn (hν : IsFreeBoundaryState betaChi ν) (O : Group)
    (hS : ∀ i σ, (WithLp.toLp 2 fun j => T.signal (i,j) (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.signal (i,j) σ))
    (hV : ∀ i a σ, (WithLp.toLp 2 fun j => T.velocity i a j (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.velocity i a j σ)) (y : Noise) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
      mixed ν T.signal T.velocity (turn I O y) n i b =
        mixed ν T.signal T.velocity y n i b := by
  let q := score T.signal T.velocity
  let E := fun z => posterior ν T.signal z
  have ht := score_turn O hS hV y
  have h₁ (i : I) (a : Axis) : E (turn I O y) (q (turn I O y) i a) = E y (q y i a) :=
    posterior_turn hν O hS y (ht i a)
  have h₂ (i j : I) (a b : Axis) :
      E (turn I O y) (q (turn I O y) i a * q (turn I O y) j b) =
        E y (q y i a * q y j b) := by
    apply posterior_turn hν O hS
    simp only [q, Pi.mul_apply, ht, implies_true]
  have h₃ (i j k : I) (a b c : Axis) :
      E (turn I O y) (q (turn I O y) i a * q (turn I O y) j b * q (turn I O y) k c) =
        E y (q y i a * q y j b * q y k c) := by
    apply posterior_turn hν O hS
    simp only [q, Pi.mul_apply, ht, implies_true]
  dsimp only [E, q] at h₁ h₂ h₃
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · rfl
  · rfl
  · simp only [mixed, h₁, h₂]
  · simp only [mixed, h₁, h₂, h₃]
  · rfl

theorem mixed_report_turn (hν : IsFreeBoundaryState betaChi ν) (O : Group)
    (hS : ∀ i σ, (WithLp.toLp 2 fun j => T.signal (i,j) (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.signal (i,j) σ))
    (hV : ∀ i a σ, (WithLp.toLp 2 fun j => T.velocity i a j (rotateConfig O σ)) =
      O (WithLp.toLp 2 fun j => T.velocity i a j σ)) (σ : SpinConfiguration 2) (ξ : Noise)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    mixed ν T.signal T.velocity (Mesh.Grid.report T (rotateConfig O σ) (turn I O ξ)) n i b =
      mixed ν T.signal T.velocity (Mesh.Grid.report T σ ξ) n i b := by
  rw [report_turn O hS]
  exact mixed_turn hν O hS hV _ n i b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
