module

public import ONModel3D.StatisticalMechanics.Cylinder.Bias.Compare
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Small

/-! Removing the orienting field costs a vanishing error for uniformly bounded invariant readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (total fieldLaw fieldFactor fieldFactor_pos)
open Shape (Phi Phi_pos radialError)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  {β h m ρ C : ℝ} {F : PeriodicConfig N T → ℝ}

open Filter
open Shape (widths)
open FixedCenter.Large (prismMap)

variable {M : ℕ} [NeZero M] {t : ℕ+ → ℝ}

abbrev tilt (N L : ℕ+) (β : ℝ) (M : ℕ) [NeZero M] (s : ℝ) :=
  (fieldLaw β (prismMap (M * L.val) L.val) (0 : Fin N) s).toMeasure

def price (N L : ℕ+) (β ρ m : ℝ) (M : ℕ) [NeZero M] (s : ℝ) :=
  2 * ((Shape.field L ρ m s * (Fintype.card (Periodic.T (M * L.val) L) : ℝ)) / m *
    (Shape.errorAt N L β ρ m M s + Shape.radialError (Periodic.law N L β (M * L.val)) m))

theorem price_eq (N L : ℕ+) (β ρ : ℝ) (hm : 0 < m) (M : ℕ) [NeZero M] (s : ℝ) :
    price N L β ρ m M s = 2 * ρ * M / m ^ 2 *
      ((L.val : ℝ) * s * Shape.errorAt N L β ρ m M s +
        L.val * s * Shape.radialError (Periodic.law N L β (M * L.val)) m) := by
  rw [price, Shape.field, Shape.card_period]
  have := Shape.width_pos L
  field_simp

theorem price_limit (hm : 0 < m) (hs : Shape.SmallEndpoint N β ρ m M t) :
    Tendsto (fun L => price N L β ρ m M (t L)) widths (𝓝 0) := by
  have h := (hs.2.add hs.1).const_mul (2 * ρ * M / m ^ 2)
  rw [add_zero,mul_zero] at h
  exact h.congr (fun L => (price_eq N L β ρ hm M (t L)).symm)

theorem remove (hρ : 0 < ρ) (hm : 0 < m) (ht : ∀ᶠ L in widths, 0 < t L)
    (hs : Shape.SmallEndpoint N β ρ m M t) (hc : 0 ≤ C)
    {F : (L : ℕ+) → PeriodicConfig N (Periodic.T (M*L.val) L) → ℝ}
    (hi : ∀ L, Invariant (F L)) (hf : ∀ L, Measurable (F L)) (hb : ∀ L σ, ‖F L σ‖ ≤ C) :
    Tendsto (fun L =>
      (∫ σ, F L σ ∂tilt N L β M (Shape.field L ρ m (t L))) -
        ∫ σ, F L σ ∂Periodic.law N L β (M*L.val)) widths (𝓝 0) := by
  have hd := (price_limit hm hs).const_mul C
  rw [mul_zero] at hd
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [ht] with L hL
  have ht' := (hi L).compare (hf L) (hb L) hc β
    (prismMap (M*L.val) L.val) (Shape.field L ρ m (t L)) hm
  have hp : 0 ≤ Shape.field L ρ m (t L) := by unfold Shape.field; positivity
  rw [abs_of_nonneg (mul_nonneg hp (Nat.cast_nonneg _))] at ht'
  rw [Real.norm_eq_abs]
  exact ht'

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias
end
