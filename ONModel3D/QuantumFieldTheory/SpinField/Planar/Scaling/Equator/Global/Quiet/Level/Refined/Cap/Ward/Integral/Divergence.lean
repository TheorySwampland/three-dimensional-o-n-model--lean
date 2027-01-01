module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Integral.Function
import Mathlib.Tactic.Ring

/-! Weighted spatial and temporal identities from two exact disk
flux integrals. Each primitive contains a factor vanishing at the rim. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Integral

open MeasureTheory Metric Real Set
open scoped Topology

variable {D : ℝ} {F G : ℂ → ℝ}

open Test (x y constant)

theorem divergence (hD : 0 < D) (F G : Test D)
    (hF : ∀ z : ℂ, ‖z‖ = D → F.val z = 0)
    (hG : ∀ z : ℂ, ‖z‖ = D → G.val z = 0) :
    (∫ z in ball 0 D, F.dx z + G.dy z) = 0 := by
  have h₁ : IntegrableOn F.dx (ball 0 D) := (F.cont_x.integrableOn_compact (isCompact_closedBall 0 D)).mono_set
    ball_subset_closedBall
  have h₂ : IntegrableOn G.dy (ball 0 D) := (G.cont_y.integrableOn_compact (isCompact_closedBall 0 D)).mono_set
    ball_subset_closedBall
  rw [integral_add h₁ h₂,horizontal hD F.cont F.cont_x hF F.slope_x,
    vertical hD G.cont G.cont_y hG G.slope_y,add_zero]

def cap (D : ℝ) : Test D :=
  (constant (D^2)).sub (((x D).mul (x D)).add ((y D).mul (y D)))

theorem cap_val (z : ℂ) (D : ℝ) : (cap D).val z = D^2 - ‖z‖^2 := by
  simp only [cap,Test.sub,Test.constant,Test.add,Test.mul,x,y,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

private theorem cap_zero (z : ℂ) (hz : ‖z‖ = D) : (cap D).val z = 0 := by
  rw [cap_val,hz,sub_self]

theorem time (hD : 0 < D) (F G : Test D) :
    (∫ z in ball 0 D, (D^2-‖z‖^2) *
      ((D^2-‖z‖^2) * (F.dx z + G.dy z) - 4*(z.re * F.val z + z.im * G.val z))) = 0 := by
  let p := cap D
  have he := divergence hD (p.mul (p.mul F)) (p.mul (p.mul G))
    (fun z hz => by change (cap D).val z * _ = 0; rw [cap_zero z hz,zero_mul])
    (fun z hz => by change (cap D).val z * _ = 0; rw [cap_zero z hz,zero_mul])
  refine Eq.trans ?_ he
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  simp only [p,cap,Test.sub,Test.constant,Test.add,Test.mul,x,y,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

private def direction (D : ℝ) (b u : Test D) (i : ℝ) : Test D :=
  ((constant 2).mul (b.mul u)).sub
    ((constant i).mul ((constant (D^2)).add (((x D).mul (x D)).add ((y D).mul (y D)))))

theorem spatial (hD : 0 < D) (F : Test D) (a b : ℝ) :
    (∫ z in ball 0 D, (D^2-‖z‖^2) *
      (6*(a*z.re+b*z.im)*F.val z +
        2*(a*z.re+b*z.im)*(z.re*F.dx z + z.im*F.dy z) -
        (‖z‖^2+D^2)*(a*F.dx z + b*F.dy z))) = 0 := by
  let p := cap D
  let c := ((constant a).mul (x D)).add ((constant b).mul (y D))
  let U := (direction D c (x D) a).mul F
  let V := (direction D c (y D) b).mul F
  have he := divergence hD (p.mul U) (p.mul V)
    (fun z hz => by change (cap D).val z * _ = 0; rw [cap_zero z hz,zero_mul])
    (fun z hz => by change (cap D).val z * _ = 0; rw [cap_zero z hz,zero_mul])
  refine Eq.trans ?_ he
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  simp only [p,c,U,V,direction,cap,Test.sub,Test.constant,Test.add,Test.mul,x,y,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Integral
end
