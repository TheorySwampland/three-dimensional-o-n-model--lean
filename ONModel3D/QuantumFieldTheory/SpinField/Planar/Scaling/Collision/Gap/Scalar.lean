module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Definition

/-! Keep the deficit of the old word on the right. A quadratic
inequality absorbs the two mixed terms from the inserted overlap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

theorem absorb {t c z p b D : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hz : z ^ 2 ≤ D * (2 * p * b)) :
    2 * t * c * z ≤ D * p + 2 * t^2 * c^2 * b := by
  let x := D * p
  let y := 2 * t^2 * c^2 * b
  have hx : 0 ≤ x := mul_nonneg hD hp
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : (2*t*c*z)^2 ≤ (x+y)^2 := by
    have hq := sq_nonneg (x-y)
    have ht : (2*t*c*z)^2 ≤ 4*x*y := by
      unfold x y
      linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg (2*t*c))]
    linarith only [hq,ht]
  exact le_of_sq_le_sq hxy (add_nonneg hx hy)

theorem contrast {f g h m b : ℝ} (hf : 0 < f) (hbg : b < 2)
    (hg : f / 4 ≤ g) (hu : g ≤ f)
    (hh : |h - g| ≤ (2-b) / 96 * f)
    (hm : |m - b*g^2| ≤ (2-b) / 96 * f^2) :
    (2-b) / 32 * f^2 ≤ 2*g*h - m := by
  have hn : 0 < 2-b := sub_pos.mpr hbg
  have hp : 0 ≤ g := (by linarith only [hf,hg])
  have hlo := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2) hn.le
  have herr := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hp
  have hu' := mul_le_mul_of_nonneg_right hu (show 0 ≤ (2-b)/96*f by positivity)
  linarith only [hlo,herr,hu',(abs_le.mp hm).2]

theorem lower {t f g p b D Q c A V : ℝ}
    (hf : 0 < f) (ht : 0 < t)
    (hb : 1/16 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 16*f)
    (hp : 0 ≤ p) (hp' : p ≤ 16*g) (hg : g ≤ V*f)
    (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hm : t*(A*f^2)*b ≤ p*(2*D + Q*t^2*g) + 2*t^2*c^2*b) :
    t*A*f^2 ≤ 512*V*f*D + (256*Q*V^2+512)*t^2*f^2 := by
  have hb' : 0 < b := by linarith
  have hg' : 0 ≤ g := by linarith only [hp,hp']
  have hV : 0 ≤ V := nonneg_of_mul_nonneg_left (hg'.trans hg) hf
  have hpb : p ≤ 256 * (V*f) * b := calc
    _ ≤ 16 * (V*f) := hp'.trans (mul_le_mul_of_nonneg_left hg (by norm_num))
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 256 * (V*f))]
  have herr := mul_le_mul hpb (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ Q*t^2))) (by positivity : 0 ≤ 2*D + Q*t^2*g) (by positivity)
  have hcc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hc' 2)
    (by positivity : 0 ≤ 2*t^2*b)
  apply (mul_le_mul_iff_left₀ hb').mp
  linarith only [hm,herr,hcc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
