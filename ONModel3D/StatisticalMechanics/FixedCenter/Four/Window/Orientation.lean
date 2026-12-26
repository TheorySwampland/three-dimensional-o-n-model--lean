module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Definition

/-! Remove a single planar bond under an endpoint insertion estimate.
The negative sign is put into the endpoint multiplier, so both scalar
rates in the exponential estimate remain nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable {i j : Fin N} [Fintype V] {x y : V} {W : (V → Spin N) → ℂ}

theorem remove_bond (hw : Trace.Inserts x y W B) (hW : Continuous W) (hij : i ≠ j)
    (a : ℝ) (hβ : 0 ≤ β) :
    Trace.Inserts x y
      (fun σ => Complex.exp (-(β:ℂ) * Trace.bond i j a (σ x) (σ y)) * W σ)
      (Real.exp (β * Real.cosh a) * B) := by
  let f := coord i j
  let g (z : Spin N) := conj (f z)
  let r := β * (Real.exp a / 2)
  let s := β * (Real.exp (-a) / 2)
  have hr : 0 ≤ r := mul_nonneg hβ (half_pos (Real.exp_pos _)).le
  have hs : 0 ≤ s := mul_nonneg hβ (half_pos (Real.exp_pos _)).le
  have hf : Continuous f := QuantumFieldTheory.SpinField.Critical.Charge.continuous_coord _ _
  have hg : Continuous g := Complex.continuous_conj.comp hf
  have hF : ∀ z, ‖f z‖ ≤ 1 := Trace.norm_coord_le hij
  have hG : ∀ z, ‖g z‖ ≤ 1 := by simpa only [g, Complex.norm_conj] using hF
  have hnF : ∀ z, ‖-f z‖ ≤ 1 := fun z => (norm_neg _).trans_le (hF z)
  have hnG : ∀ z, ‖-g z‖ ≤ 1 := fun z => (norm_neg _).trans_le (hG z)
  have h₁ := hw.tilt hW hr hg.neg hf hnG hF
  have hc : Continuous fun σ => Complex.exp ((r:ℂ) * (-g (σ x) * f (σ y))) * W σ :=
    (continuous_const.mul ((hg.neg.comp (continuous_apply x)).mul
      (hf.comp (continuous_apply y)))).cexp.mul hW
  have h₂ := h₁.tilt hc hs hf.neg hg hnF hG
  have hb : β * Real.cosh a = s + r := by
    rw [Real.cosh_eq]
    unfold s r
    ring
  have he (σ : V → Spin N) :
      -(β:ℂ) * Trace.bond i j a (σ x) (σ y) =
        (s:ℂ) * ((-f) (σ x) * g (σ y)) + (r:ℂ) * ((-g) (σ x) * f (σ y)) := by
    unfold s r g f Trace.bond
    simp only [Pi.neg_apply]
    push_cast
    ring
  simp only [he, Complex.exp_add, hb, Real.exp_add, mul_assoc]
  exact h₂

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
