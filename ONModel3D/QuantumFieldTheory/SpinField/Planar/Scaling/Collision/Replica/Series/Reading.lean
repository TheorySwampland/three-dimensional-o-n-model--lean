module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Reading
import Mathlib.Tactic.Abel

/-! The multiplicities on the second sheet are read with conjugated
signs. A vertical edge therefore increments the same count on both
sheets. A previously installed tilt can be retained throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory NonGaussian.Bridge Sector StatisticalMechanics.PhaseDiagram
open XY.Current (monomial monomial_mul)
open XY (evaluation)
open Collision.Group (mix)

variable {I E : Type} [Fintype I]

def pairPhase (p n s t : I → ℕ) (z : Sample I) : Circle :=
  (monomial evaluation p / monomial evaluation n) z.1 *
    (monomial evaluation t / monomial evaluation s) z.2

theorem continuous_pairPhase (p n s t : I → ℕ) : Continuous (pairPhase p n s t) :=
  ((map_continuous _).comp continuous_fst).mul ((map_continuous _).comp continuous_snd)

theorem pairPhase_add (p n s t a b : I → ℕ) (z : Sample I) :
    pairPhase (p+a) (n+b) (s+a) (t+b) z =
      pairPhase p n s t z * (monomial evaluation a / monomial evaluation b) (z.1 / z.2) := by
  simp only [pairPhase,monomial_mul,map_div]
  let q (m : I → ℕ) := monomial evaluation m
  change (q p z.1 * q a z.1) / (q n z.1 * q b z.1) *
      ((q t z.2 * q b z.2) / (q s z.2 * q a z.2)) =
    (q p z.1 / q n z.1 * (q t z.2 / q s z.2)) * ((q a z.1 / q b z.1) / (q a z.2 / q b z.2))
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

variable [Fintype E] (g : Graph I E)

def counted (v : I → ℝ) (p n s t : I → ℕ) : ℝ :=
  mean g (fun z => XY.re (pairPhase p n s t z) * tilt v z)

theorem physical_counted [DecidableEq I] (v : I → ℝ) (P N : List (Bool × I)) :
    physical g v P N =
      counted g v (fun i => (tags true P).count i) (fun i => (tags true N).count i)
        (fun i => (tags false N).count i) (fun i => (tags false P).count i) := by
  simp only [physical,counted,word_spin,pairPhase,labels_count]

theorem counted_zero (p n s t : I → ℕ) :
    counted g 0 p n s t = residual g 1 p n * residual g 1 s t := by
  rw [residual_comm g 1 s t,residual_one,residual_one]
  simp only [counted,tilt_zero,mul_one,pairPhase,mean_character]

/-- Expand v only. No restriction is imposed on the sign of the
remaining dose w, including on the support of v. -/
theorem counted_add_mix (v w : I → ℝ) (p n s t : I → ℕ) :
    counted g (v+w) p n s t =
      mix v (fun a b => counted g w (p+a) (n+b) (s+a) (t+b)) := by
  let ρ := (XY.product I).prod (XY.product I)
  let F := fun z : Sample I => tilt w z * weight g z
  have hF : Continuous F := (continuous_tilt w).mul (continuous_weight g)
  have hz : Continuous (fun z : Sample I => z.1 / z.2) := continuous_fst.div' continuous_snd
  have he := integral_mix ρ v hF hz (continuous_pairPhase p n s t)
  rw [counted,mean_eq]
  have hin (z : Sample I) :
      XY.re (pairPhase p n s t z) * tilt (v+w) z * weight g z =
        XY.re (pairPhase p n s t z) *
          Real.exp (∑ i, v i * (2 * XY.re ((z.1 / z.2) i))) * F z := by
    rw [tilt_add,mul_assoc,mul_assoc,mul_assoc]
    rfl
  simp_rw [hin]
  rw [he,div_eq_mul_inv,← Group.mix_mul_const]
  refine congrArg (mix v) (funext fun a => funext fun b => ?_)
  simp only [counted,mean_eq,pairPhase_add,F,ρ,mul_assoc,div_eq_mul_inv]

theorem counted_mix (v : I → ℝ) (p n s t : I → ℕ) :
    counted g v p n s t = mix v (Group.Pair.joint g p n s t) := by
  have h := counted_add_mix g v 0 p n s t
  simp only [add_zero,counted_zero] at h
  exact h

theorem counted_two_mix (v w : I → ℝ) (p n s t : I → ℕ) :
    counted g (v+w) p n s t =
      mix v (fun c d => mix w (Group.Pair.joint g (p+c) (n+d) (s+c) (t+d))) := by
  simp only [counted_add_mix g v w,counted_mix g w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
