module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Residual

/-! Test the common Gram matrix in a nonnegative direction before summing over
the disclosed edges. The displaced vacuum coefficient may vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open MeasureTheory StatisticalMechanics.PhaseDiagram XY

private theorem square_bound {a b c U V T i j x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 ≤ T)
    (hi : i ∈ Set.Icc (0:ℝ) 1) (hj : j ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ 1) :
    0 ≤ b^2 * (U * U) + a^2 * (V * V) + c^2 * (T * T) +
      2*a*b * (i*j * (U*V)) - 2*b*c * (i*x * (U*T)) - 2*a*c * (x*j * (V*T)) := by
  have di : 0 ≤ 1 - i^2 := sub_nonneg.mpr
    ((pow_le_pow_left₀ hi.1 hi.2 2).trans_eq (one_pow _))
  have dj : 0 ≤ 1 - j^2 := sub_nonneg.mpr
    ((pow_le_pow_left₀ hj.1 hj.2 2).trans_eq (one_pow _))
  have hi₀ := hi.1
  have hj₀ := hj.1
  have dx := sub_nonneg.mpr hx
  linarith only [sq_nonneg (b*i*U + a*j*V - c*T),
    mul_nonneg (sq_nonneg (b*U)) di,mul_nonneg (sq_nonneg (a*V)) dj,
    mul_nonneg (show 0 ≤ 2*b*c*i*U*T by positivity) dx,
    mul_nonneg (show 0 ≤ 2*a*c*j*V*T by positivity) dx]

variable {I E : Type} [Fintype I] [DecidableEq I]
local notation "B" => List (I × I)

private def integrate (y : I) (d : B) :
    ((Fin d.length → Bool) → C(I → ℝ,ℝ)) →ₗ[ℝ] ℝ where
  toFun f := Loop.disc y d * (2 ^ d.length : ℝ)⁻¹ *
    ∑ t, ∫ p, f t p ∂Radius.law y d
  map_add' f g := by
    have h (t) := integral_add (Switch.integrable_radius y d (f t).continuous)
      (Switch.integrable_radius y d (g t).continuous)
    simp only [Pi.add_apply, ContinuousMap.add_apply, h, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,
      ← Finset.mul_sum,RingHom.id_apply]
    ring

private theorem integrate_nonneg (y : I) (d : B) {f : (Fin d.length → Bool) → C(I → ℝ,ℝ)}
    (h : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ f t p) : 0 ≤ integrate y d f := by
  refine mul_nonneg (mul_nonneg (Loop.disc_nonneg y d) (by positivity))
    (Finset.sum_nonneg fun t _ => integral_nonneg_of_ae ?_)
  filter_upwards [Radius.support y d] with p hp
  exact h t p hp.1 hp.2

variable [Fintype E] (g : Graph I E) (J : E → ℝ)

private def entry (d : B) (A D : Charge I) (ends : List I) :
    (Fin d.length → Bool) → C(I → ℝ,ℝ) :=
  fun t => ⟨fun p => (ends.map p).prod *
    (coefficient g.charge (Switch.scaled g J p) (A * shift d t) *
     coefficient g.charge (Switch.scaled g J p) (D * shift d t)), by
      have he : Continuous fun p : I → ℝ => (ends.map p).prod := by
        induction ends with
        | nil => exact continuous_const
        | cons v vs ih => exact (continuous_apply v).mul ih
      exact he.mul ((Switch.continuous_scaled_coefficient g J _).mul
        (Switch.continuous_scaled_coefficient g J _))⟩

private theorem piece_eq (d : B) (y : I) (A D : Charge I) (ends : List I) :
    piece g J y A D ends d = integrate y d (entry g J d A D ends) := rfl

variable {J}

theorem piece_direction (hJ : ∀ e, 0 ≤ J e) (d : B) (y i j x : I)
    (A D P : Charge I) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ b^2 * piece g J y A A [] d + a^2 * piece g J y D D [] d +
      c^2 * piece g J y P P [] d + 2*a*b * piece g J y A D [i,j] d -
      2*b*c * piece g J y A P [i,x] d - 2*a*c * piece g J y D P [x,j] d := by
  let f := entry g J d
  have h : 0 ≤ integrate y d (b^2 • f A A [] + a^2 • f D D [] +
      (c^2) • f P P [] + (2*a*b) • f A D [i,j] -
      (2*b*c) • f A P [i,x] - (2*a*c) • f D P [x,j]) := by
    apply integrate_nonneg
    intro t p hp hp'
    have hs (e : E) : 0 ≤ Switch.scaled g J p e :=
      mul_nonneg (hJ _) (mul_nonneg (hp _) (hp _))
    simp only [f,entry,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,ContinuousMap.add_apply,
      ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk,
      smul_eq_mul,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,one_mul]
    exact square_bound ha hb hc (coefficient_nonneg _ hs _) (coefficient_nonneg _ hs _)
      (coefficient_nonneg _ hs _) ⟨hp i,hp' i⟩ ⟨hp j,hp' j⟩ (hp' x)
  simpa only [piece_eq,f,map_sub,map_add,map_smul,smul_eq_mul] using h

theorem piece_square (hJ : ∀ e, 0 ≤ J e) (d : B) (y i j x : I)
    (A D P : Charge I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ b^2 * piece g J y A A [] d + a^2 * piece g J y D D [] d +
      4*a^2*b^2 * piece g J y P P [] d + 2*a*b * piece g J y A D [i,j] d -
      4*a*b^2 * piece g J y A P [i,x] d - 4*a^2*b * piece g J y D P [x,j] d := by
  have h := piece_direction g hJ d y i j x A D P ha hb
    (show 0 ≤ 2*a*b by positivity)
  convert h using 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
