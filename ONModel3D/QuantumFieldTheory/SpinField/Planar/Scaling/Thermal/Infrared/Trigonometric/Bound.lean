module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric.Mode

/-! The harmonic integral is zero above the spin threshold of a closed
lowering-invariant sector, separately for both real components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Insertion.Radial MeasureTheory Real
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ} {x : Space G Δ}
    {W : Submodule ℝ (Space G Δ)} {f : ℝ → ℝ}

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

include hc

theorem frequency (x : Space G Δ) (n : ℕ) :
    Spin.Frequency n (coefficient x (fun t => sin (n*t))) (coefficient x (fun t => cos (n*t))) := by
  constructor
  · refine coefficient_speed hc x (by fun_prop) (by fun_prop) ?_ ?_
    · simpa only [mul_zero,zero_add] using sin_add_nat_mul_two_pi 0 n
    intro t
    simpa only [mul_comm] using! (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_mul (n:ℝ))
  refine coefficient_speed hc x (by fun_prop) (by fun_prop) ?_ ?_
  · rw [mul_zero,cos_zero,cos_nat_mul_two_pi]
  intro t
  simpa only [neg_mul,mul_neg,mul_comm] using!
    (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_mul (n:ℝ))

include hb

theorem high (hw : Spin.Sector W) (hW : IsClosed (W : Set (Space G Δ)))
    (hu : ∀ t, turn G Δ 0 1 t x ∈ W) (hx : x ∈ Band G Δ p)
    (n : ℕ) (hn : p < n+1) :
    coefficient x (fun t => sin (n*t)) = 0 ∧ coefficient x (fun t => cos (n*t)) = 0 := by
  have hv (t) := turn_band hc hb axis_distinct t hx
  exact hw.zero hc hb (frequency hc x n) hn
    (coefficient_mem hc (by fun_prop) (Spin.closed_band hc hb p) hv)
    (coefficient_mem hc (by fun_prop) (Spin.closed_band hc hb p) hv)
    (coefficient_mem hc (by fun_prop) hW hu)
    (coefficient_mem hc (by fun_prop) hW hu)

omit hb in
def reading (x : Space G Δ) (t : ℝ) := ⟪turn G Δ 0 1 t x,x⟫_ℝ

omit hb in
theorem continuous_reading (x : Space G Δ) : Continuous (reading x) :=
  (turn_continuous hc axis_distinct x).inner continuous_const

omit hb in
theorem periodic (x : Space G Δ) : Function.Periodic (reading x) (2*π) := by
  intro t
  rw [reading,turn_add hc axis_distinct,turn_period hc axis_distinct]
  rfl

omit hb in
theorem even (x : Space G Δ) (t : ℝ) : reading x (-t) = reading x t := by
  rw [reading,reading,turn_adjoint hc axis_distinct,neg_neg,real_inner_comm]

theorem vanishes (hw : Spin.Sector W) (hW : IsClosed (W : Set (Space G Δ)))
    (hu : ∀ t, turn G Δ 0 1 t x ∈ W) (hx : x ∈ Band G Δ p)
    (n : ℕ) (hn : p < n+1) :
    (∫ t in (0:ℝ)..2*π, cos (n*t) * reading x t) = 0 ∧
    (∫ t in (0:ℝ)..2*π, sin (n*t) * reading x t) = 0 := by
  obtain ⟨hs,hc'⟩ := high hc hb hw hW hu hx n hn
  unfold reading
  rw [← coefficient_inner hc (show Continuous (fun t : ℝ => cos (n*t)) by fun_prop),
    ← coefficient_inner hc (show Continuous (fun t : ℝ => sin (n*t)) by fun_prop),hs,hc',
    inner_zero_left]
  exact ⟨rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric
end
