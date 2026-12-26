module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Weight
import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Transverse

/-! Crossed four-point estimate for the current in the wholly transverse
plane. The sign of the individual four-point functions saves a factor two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open LeeYang
open LayerBridge.Capacity (mean_const_mul mean_sub)
open ExternalField.Decay (continuous_coord)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

def quad (a b x y : V) (σ : V → Spin N) : ℝ :=
  (σ a).val A.k * (σ b).val A.k * ((σ x).val A.j * (σ y).val A.j)

omit [Fintype V] in
theorem continuous_quad (a b x y : V) : Continuous (quad A a b x y) :=
  ((continuous_coord a A.k).mul (continuous_coord b A.k)).mul
    ((continuous_coord x A.j).mul (continuous_coord y A.j))

theorem transverse_eq (f : V → ℝ) (e d : E) :
    let Q := fun a b x y => mean (A.action f) (quad A a b x y)
    corr A f A.k A.j e d = A.J e * A.J d *
      (Q (A.u e) (A.u d) (A.v e) (A.v d) - Q (A.u e) (A.v d) (A.v e) (A.u d) -
        (Q (A.v e) (A.u d) (A.u e) (A.v d) - Q (A.v e) (A.v d) (A.u e) (A.u d))) := by
  intro Q
  have h (x y : V) : Continuous (fun σ => quad A x (A.u d) y (A.v d) σ -
      quad A x (A.v d) y (A.u d) σ) :=
    (continuous_quad A _ _ _ _).sub (continuous_quad A _ _ _ _)
  have hH := Probe.continuous_action A f
  unfold Q
  rw [← mean_sub _ (continuous_quad A _ _ _ _) (continuous_quad A _ _ _ _) hH,
    ← mean_sub _ (continuous_quad A _ _ _ _) (continuous_quad A _ _ _ _) hH,
    ← mean_sub _ (h _ _) (h _ _) hH, ← mean_const_mul]
  refine congrArg (mean _) (funext fun σ => ?_)
  simp only [quad, current]
  ring

theorem abs_corr_transverse (hf : 0 ≤ f) (e d : E) :
    |corr A f A.k A.j e d| ≤ A.J e * A.J d *
      (2 * (A.T f (A.u e) (A.u d) ^ 2 + A.T f (A.u e) (A.v d) ^ 2 +
        A.T f (A.v e) (A.u d) ^ 2 + A.T f (A.v e) (A.v d) ^ 2)) := by
  rw [transverse_eq, abs_mul, abs_of_nonneg (mul_nonneg (A.ferro e) (A.ferro d))]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (mul_nonneg (A.ferro e) (A.ferro d))
  have h (a b x y : V) : mean (A.action f) (quad A a b x y) ∈ Set.Icc 0
      (A.T f a b ^ 2 + A.T f a y ^ 2 + A.T f x b ^ 2 + A.T f x y ^ 2) :=
    Mark.transverse A hf a b x y
  have h₁ := h (A.u e) (A.u d) (A.v e) (A.v d)
  have h₂ := h (A.u e) (A.v d) (A.v e) (A.u d)
  have h₃ := h (A.v e) (A.u d) (A.u e) (A.v d)
  have h₄ := h (A.v e) (A.v d) (A.u e) (A.u d)
  constructor
  · linarith only [h₁.1, h₂.2, h₃.2, h₄.1]
  · linarith only [h₁.2, h₂.1, h₃.1, h₄.2]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
