module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle.Holder
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Open the cycle in turn at each of its four edges. Each remaining
path can be summed from the final vertex to its root using only row
moments. The geometric mean of the four path bounds counts each edge
exactly once after Holder's inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle

open Real

variable {I : Type*} [Fintype I] {w : I → ℝ} {G H K L : I → I → ℝ} {A B C D : ℝ}

private abbrev Quad (I : Type*) := I × I × I × I

private def mass (w : I → ℝ) (v : Quad I) := w v.1*w v.2.1*w v.2.2.1*w v.2.2.2

private def path (G H K : I → I → ℝ) (v : Quad I) :=
  G v.1 v.2.1 ^ (1/3:ℝ) * H v.2.1 v.2.2.1 ^ (1/3:ℝ) *
    K v.2.2.1 v.2.2.2 ^ (1/3:ℝ)

private def turn (I : Type*) : Quad I ≃ Quad I where
  toFun v := (v.2.1,v.2.2.1,v.2.2.2,v.1)
  invFun v := (v.2.2.2,v.1,v.2.1,v.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def total (w : I → ℝ) (f : Quad I → ℝ) := ∑ v, mass w v * (f v)^4

private theorem rotate (w : I → ℝ) (f : Quad I → ℝ) :
    total w (f ∘ turn I) = total w f := by
  unfold total
  rw [← (turn I).sum_comp (fun v => mass w v * (f v)^4)]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only [mass,turn,Equiv.coe_fn_mk,Function.comp_apply]
  ac_rfl

private theorem path_le (hw : ∀ i, 0 ≤ w i) (hw' : (∑ i, w i) ≤ 1)
    (hg : Row w G A) (hh : Row w H B) (hk : Row w K C) :
    total w (path G H K) ≤ A^(4/3:ℝ) * B^(4/3:ℝ) * C^(4/3:ℝ) := by
  have ha := hg.nonneg
  have hb := hh.nonneg
  have hc := hk.nonneg
  unfold total
  simp only [Fintype.sum_prod_type,path,mass,mul_pow,root_four (hg.entry _ _).1,
    root_four (hh.entry _ _).1,root_four (hk.entry _ _).1]
  have h₃ (a b c : I) :
      (∑ d, w a*w b*w c*w d *
        (G a b^(4/3:ℝ)*H b c^(4/3:ℝ)*K c d^(4/3:ℝ))) ≤
        (w a*w b*G a b^(4/3:ℝ)) * (w c*H b c^(4/3:ℝ)) * C^(4/3:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk.row c)
      (mul_nonneg (mul_nonneg (mul_nonneg (hw a) (hw b)) (rpow_nonneg (hg.entry _ _).1 _))
        (mul_nonneg (hw c) (rpow_nonneg (hh.entry _ _).1 _))))
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ac_rfl)
  have h₂ (a b : I) :
      (∑ c, ∑ d, w a*w b*w c*w d *
        (G a b^(4/3:ℝ)*H b c^(4/3:ℝ)*K c d^(4/3:ℝ))) ≤
        (w a*w b*G a b^(4/3:ℝ)) * B^(4/3:ℝ) * C^(4/3:ℝ) := by
    refine (Finset.sum_le_sum fun c _ => h₃ a b c).trans ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh.row b)
      (mul_nonneg (mul_nonneg (hw a) (hw b)) (rpow_nonneg (hg.entry _ _).1 _)))
      (by positivity)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h₂ a b).trans ?_
  simp only [← Finset.sum_mul,mul_assoc (w _) (w _),← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hg.row a) (hw a)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) hw'

private theorem restore {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    let a := x^(1/3:ℝ)
    let b := y^(1/3:ℝ)
    let c := z^(1/3:ℝ)
    let d := t^(1/3:ℝ)
    (a*b*c*(b*c*d)) * (c*d*a*(d*a*b)) = x*y*z*t := by
  intro a b c d
  calc
    _ = a^3*b^3*c^3*d^3 := by ring
    _ = _ := by rw [root_cube hx,root_cube hy,root_cube hz,root_cube ht]

private theorem total_nonneg (hw : ∀ i, 0 ≤ w i) (f : Quad I → ℝ) : 0 ≤ total w f :=
  Finset.sum_nonneg fun v _ => mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)) (hw _)) (by positivity)

theorem mixed_bound (hw : ∀ i, 0 ≤ w i) (hw' : (∑ i, w i) ≤ 1)
    (hg : Row w G A) (hh : Row w H B) (hk : Row w K C) (hl : Row w L D) :
    (∑ a, ∑ b, ∑ c, ∑ d, w a*w b*w c*w d*G a b*H b c*K c d*L d a) ≤ A*B*C*D := by
  let t := turn I
  let f₁ := path G H K
  let f₂ := path H K L ∘ t
  let f₃ := path K L G ∘ t ∘ t
  let f₄ := path L G H ∘ t ∘ t ∘ t
  have h₀ (v : Quad I) : 0 ≤ mass w v :=
    mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)) (hw _)
  have hq := four h₀ f₁ f₂ f₃ f₄
  have he (v : Quad I) :
      mass w v * ((f₁ v * f₂ v) * (f₃ v * f₄ v)) =
        w v.1*w v.2.1*w v.2.2.1*w v.2.2.2 * G v.1 v.2.1 * H v.2.1 v.2.2.1 *
          K v.2.2.1 v.2.2.2 * L v.2.2.2 v.1 := by
    have heq := restore (hg.entry v.1 v.2.1).1 (hh.entry v.2.1 v.2.2.1).1
      (hk.entry v.2.2.1 v.2.2.2).1 (hl.entry v.2.2.2 v.1).1
    exact (congrArg (mass w v * ·) heq).trans (by unfold mass; ac_rfl)
  rw [show (∑ v, mass w v * ((f₁ v*f₂ v)*(f₃ v*f₄ v))) =
      ∑ a, ∑ b, ∑ c, ∑ d, w a*w b*w c*w d*G a b*H b c*K c d*L d a by
        simp only [he,Fintype.sum_prod_type]] at hq
  have ha := hg.nonneg
  have hb := hh.nonneg
  have hc := hk.nonneg
  have hd := hl.nonneg
  refine le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity) (hq.trans ?_)
  change total w f₁ * total w f₂ * (total w f₃ * total w f₄) ≤ _
  simp only [f₁,f₂,f₃,f₄,t,← Function.comp_assoc,rotate]
  have h₁ := path_le hw hw' hg hh hk
  have h₂ := path_le hw hw' hh hk hl
  have h₃ := path_le hw hw' hk hl hg
  have h₄ := path_le hw hw' hl hg hh
  have h₅ := mul_le_mul h₁ h₂ (total_nonneg hw _) (by positivity)
  have h₆ := mul_le_mul h₃ h₄ (total_nonneg hw _) (by positivity)
  refine (mul_le_mul h₅ h₆ (mul_nonneg (total_nonneg hw _) (total_nonneg hw _))
    (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,← moment_cube ha,← moment_cube hb,← moment_cube hc,← moment_cube hd]
  ring

theorem bound (hw : ∀ i, 0 ≤ w i) (hw' : (∑ i, w i) ≤ 1)
    (hg : Row w G A) (hh : Row w H B) : quadruple w G H ≤ A * B^3 :=
  (mixed_bound hw hw' hg hh hh hh).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle
end
