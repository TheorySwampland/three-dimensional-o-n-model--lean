module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Arm

/-! Move the two complete exterior words behind the visited middle
word. Each exterior word then costs at most its response evaluated
at the final table of the middle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A D : I → Prop}

theorem complete (hq : 0 ≤ q) (a b x y : I) :
    act (bare G a x) (act (bare G y b) (Z G)) q ≤
      Z G q * (leg G x a q * leg G y b q) := by
  let F := leg G y b
  have he : act (bare G a x) (act (bare G y b) (Z G)) q =
      act (bare G a x) (Z G * F) q := by
    refine tsum_congr fun w => congrArg (bare G a x w * ·) ?_
    suffices ht : ∀ r : I → ℝ, 0 ≤ r →
        integrate w (act (bare G y b) (Z G)) r = integrate w (Z G * F) r from ht q hq
    induction w with
    | nil =>
      intro r hr
      exact read_simple G y b hr
    | cons i w ih =>
      intro r hr
      rw [integrate,integrate,primitive,primitive]
      exact setLIntegral_congr_fun measurableSet_Ioo fun t ht =>
        ih _ (record_nonneg (a := i) (h := initial r) hr ht.1.le)
  rw [he,bare_act G (leg_measurable G y b)]
  refine mul_le_mul_right ?_ _
  rw [mul_comm,leg,leg,response_comm G q x a,← ordinary_total G hq a x,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun v => terminal_le G hq a x (fun r _ hr => leg_mono G hr y b) v

omit G in
theorem atom_bound {N : ℕ} (a x y b : ↥(box N)) (u : List ↥(box N)) :
    (∑' v, ∑' w, atom a x y b v u w) ≤
      Marked.read (Chosen.graph N) 1 x y (fun r =>
        leg (Chosen.graph N) x a r * leg (Chosen.graph N) y b r) u := by
  let g := Chosen.graph N
  let W := act (bare g y b) (Z g)
  have hW := measurable_act (bare g y b) (measurable_Z g)
  have hx (w : List ↥(box N)) : Measurable fun s =>
      bare g y b w * integrate w (Z g) s := (measurable_integrate _ (measurable_Z _)).const_mul _
  have hv (v : List ↥(box N)) : Measurable fun s =>
      bare g a x v * integrate v W s := (measurable_integrate _ hW).const_mul _
  apply (ENNReal.mul_le_mul_iff_right (Z_pos g 1).ne' (Z_top g 1)).mp
  rw [← bare_word g (F := fun r => leg g x a r * leg g y b r)
    ((leg_measurable g x a).mul (leg_measurable g y b))]
  refine le_trans ?_ (mul_le_mul_right
    (integrate_mono u zero_le_one le_rfl fun s hs _ => complete g hs a b x y) _)
  change Z g 1 * _ ≤ bare g x y u * integrate u (act (bare g a x) W) 1
  unfold act
  rw [integrate_sum u hv,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  refine le_of_eq (tsum_congr fun v => ?_)
  rw [integrate_smul u (measurable_integrate v hW),integrate_comm u v hW]
  unfold act
  rw [funext (integrate_sum u hx),integrate_sum v (fun w => measurable_integrate u (hx w))]
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [funext (integrate_smul u (measurable_integrate w (measurable_Z g)) (bare g y b w)),
    integrate_smul v (measurable_integrate u (measurable_integrate w (measurable_Z g))),
    atom,ENNReal.mul_div_cancel (Z_pos g 1).ne' (Z_top g 1),
    Signed.integrate_append,Signed.integrate_append]
  ac_rfl

omit G in
theorem joint {N : ℕ} (a x y b : ↥(box N)) (A : ↥(box N) → Prop) :
    (∑' v, ∑' u, ∑' w, mark A u * atom a x y b v u w) ≤
      read (Chosen.graph N) 1 x y A (fun r =>
        leg (Chosen.graph N) x a r * leg (Chosen.graph N) y b r) := by
  rw [tsum_comm]
  refine tsum_le_tsum fun u => ?_
  simp only [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (atom_bound a x y b u) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
