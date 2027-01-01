module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Length

/-! Pay all fixed coefficient constants with the same half-power of the moving comparison scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset WordJet PowerSeries Reference Real
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {ι : Type} {l : Filter ι} {a : ι → ℝ}
    {B C c L H γ : ℝ} {D : ℕ}

theorem small {l : Filter ℕ} {a : ℕ → ℝ} (ha : PositiveScale l a) (hD : 1 ≤ D) :
    ∃ η > (0:ℝ), ∀ M : ℝ, ∀ᶠ s in l, M*exp (η*depth a D s) ≤ (√(a s))⁻¹ := by
  obtain ⟨c,hc,hh⟩ := Observation.allowance ha D
  refine ⟨c/4,by positivity,fun M => ?_⟩
  filter_upwards [ha.pos,hh,(Observation.top ha hD).eventually (Toll.absorb (M^2) hc)]
    with s hp h₁ h₂
  apply le_of_sq_le_sq _ (by positivity)
  rw [inv_pow,sq_sqrt hp.le,mul_pow,sq (exp _),← exp_add,← add_mul,
    show c/4+c/4=c/2 by ring]
  exact h₂.trans h₁

theorem growth (hγ : 0 ≤ γ) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ exp (γ*j)^2 ∧ 1 + exp (γ*j)^2 ≤ exp ((1+2*γ)*j) := by
  have hl : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hh := one_le_exp_iff.mpr (mul_nonneg hγ (Nat.cast_nonneg j))
  refine ⟨sq_nonneg _,?_⟩
  rw [add_mul,one_mul,exp_add,mul_assoc,two_mul (γ*j),exp_add]
  have ht : 2 ≤ exp (j:ℝ) := by linarith only [add_one_le_exp (j:ℝ),hl]
  rw [sq]
  exact (add_le_add (one_le_mul_of_one_le_of_one_le hh hh) le_rfl).trans
    ((two_mul _).ge.trans (mul_le_mul_of_nonneg_right ht (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
