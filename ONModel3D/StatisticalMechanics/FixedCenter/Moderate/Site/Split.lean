module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Slice
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadratic
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Tower

/-! The equal charge part of an unread pendant, moderate.md, section 4. Given all
projections outside the plane it is at least the fourth power of the magnetization, so
it lies above every tangent of the fourth power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Plane (place bracket magnet split radius)

theorem tangent_le (m g : ℝ) : 4 * g ^ 3 * m - 3 * g ^ 4 ≤ m ^ 4 := by
  nlinarith only [mul_nonneg (sq_nonneg (m - g)) (add_nonneg (sq_nonneg (m + g))
    (mul_nonneg zero_le_two (sq_nonneg g)))]

section Graph

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}
  (hab : a ≠ b) (S : Finset I) (σ : I → Spin N) {u v : E → I} {J : E → ℝ} {h : I → ℝ}
  {U : (I → Spin N) → ℝ}

theorem split_tangent (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (hU : Large.Plane.Visible hab U)
    (hc : Continuous U) (i : I) {φ g : Spin N → ℝ} (hφ : Continuous φ) (hg : Continuous g)
    (h0 : ∀ t, 0 ≤ φ t) (hφ' : ∀ t z, φ (joinSpin hab (spinProj a b t, z)) = φ t)
    (hg' : ∀ t z, g (joinSpin hab (spinProj a b t, z)) = g t) :
    ∫ τ, (4 * g (τ i) ^ 3 * (τ i).val a - 3 * g (τ i) ^ 4) * φ (τ i) *
        Real.exp (Large.Plane.energy a u v J h U τ) ∂sliceLaw hab S σ ≤
      ∫ τ, ((τ i).val a ^ 2 - (τ i).val b ^ 2) * φ (τ i) *
        Real.exp (Large.Plane.energy a u v J h U τ) ∂sliceLaw hab S σ := by
  have hw := (Large.Plane.continuous_energy (a := a) (u := u) (v := v) (J := J) (h := h) hc).rexp
  have hs (k : Fin N) : Continuous fun τ : I → Spin N => (τ i).val k :=
    ((PiLp.continuous_apply 2 _ k).comp continuous_subtypeVal).comp (continuous_apply i)
  have hf : Continuous fun τ : I → Spin N => φ (τ i) := hφ.comp (continuous_apply i)
  have hk : Continuous fun τ : I → Spin N => g (τ i) := hg.comp (continuous_apply i)
  let A (τ : I → Spin N) : ℝ := (4 * g (τ i) ^ 3 * (τ i).val a - 3 * g (τ i) ^ 4) * φ (τ i) *
    Real.exp (Large.Plane.energy a u v J h U τ)
  let B (τ : I → Spin N) : ℝ := ((τ i).val a ^ 2 - (τ i).val b ^ 2) * φ (τ i) *
    Real.exp (Large.Plane.energy a u v J h U τ)
  have hA : Continuous A := (((((continuous_const.mul (hk.pow 3)).mul (hs a)).sub
    (continuous_const.mul (hk.pow 4)))).mul hf).mul hw
  have hB : Continuous B := ((((hs a).pow 2).sub ((hs b).pow 2)).mul hf).mul hw
  change ∫ τ, A τ ∂sliceLaw hab S σ ≤ ∫ τ, B τ ∂sliceLaw hab S σ
  have hl {F : (I → Spin N) → ℝ} (hF : Continuous F) :
      Integrable (fun τ => ∫ x, F (place hab τ x) ∂XY.product I) (sliceLaw hab S σ) :=
    slice_integrable hab S σ (Large.Plane.continuous_integral
      (G := fun τ x => F (place hab τ x)) (hF.comp (Large.Plane.continuous_place hab)))
  rw [integral_place hab S σ hA, integral_place hab S σ hB]
  refine integral_mono (hl hA) (hl hB) fun τ => ?_
  let q := Large.Plane.charge u v
  let W := XY.angleWeight q (Large.Plane.coupling a b u v J h τ) 1
  let Z := XY.partition q (Large.Plane.coupling a b u v J h τ) 1
  let c := Real.exp (Large.Plane.visibleExchange a b u v J τ + U τ)
  have hZ : 0 < Z := XY.partition_pos _ _ _
  have he (x : I → Circle) := Large.Plane.exp_energy_place (a := a) (u := u) (v := v) (J := J)
    (h := h) hab hU τ x
  have h1 : ∫ x, A (place hab τ x) ∂XY.product I =
      φ (τ i) * c * ((4 * g (τ i) ^ 3 * magnet a b u v J h τ i - 3 * g (τ i) ^ 4) * Z) := by
    have hm := Large.Plane.bracket_mul (a := a) (b := b) (u := u) (v := v) (J := J) (h := h) τ
      (fun x => XY.re (x i))
    have hi : Integrable (fun x : I → Circle => XY.re (x i) * W x) (XY.product I) :=
      ((XY.continuous_re.comp (continuous_apply i)).mul
        (Large.Plane.continuous_weight.comp (continuous_const.prodMk
          continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hj : Integrable W (XY.product I) :=
      (Large.Plane.continuous_weight.comp (continuous_const.prodMk
        continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hz : ∫ x, W x ∂XY.product I = Z := rfl
    have hp (x : I → Circle) : A (place hab τ x) =
        φ (τ i) * c * (4 * g (τ i) ^ 3 * radius a b (τ i)) * (XY.re (x i) * W x) -
          φ (τ i) * c * (3 * g (τ i) ^ 4) * W x := by
      simp only [A, he, Large.Plane.place_first]
      rw [show φ (place hab τ x i) = φ (τ i) from hφ' _ _,
        show g (place hab τ x i) = g (τ i) from hg' _ _]
      ring
    simp only [hp]
    rw [integral_sub (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
      hz, ← hm, magnet]
    ring
  have h2 : ∫ x, B (place hab τ x) ∂XY.product I =
      φ (τ i) * c * (split a b u v J h τ i i * Z) := by
    have hm := Large.Plane.bracket_mul (a := a) (b := b) (u := u) (v := v) (J := J) (h := h) τ
      (fun x => XY.re (x i * x i))
    have hp (x : I → Circle) : B (place hab τ x) =
        φ (τ i) * c * radius a b (τ i) ^ 2 * (XY.re (x i * x i) * W x) := by
      have hr : XY.re (x i * x i) = XY.re (x i) ^ 2 - XY.im (x i) ^ 2 := by
        simp only [XY.re, XY.im, Circle.coe_mul, Complex.mul_re]
        ring
      simp only [B, he, Large.Plane.place_first, Large.Plane.place_second, hr]
      rw [show φ (place hab τ x i) = φ (τ i) from hφ' _ _]
      ring
    simp only [hp]
    rw [integral_const_mul, ← hm, split]
    ring
  change ∫ x, A (place hab τ x) ∂XY.product I ≤ ∫ x, B (place hab τ x) ∂XY.product I
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hZ.le)
    (mul_nonneg (h0 _) (Real.exp_pos _).le)
  exact (tangent_le _ _).trans (Large.Plane.magnet_pow_four_le_split hJ hh τ i)

end Graph

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
