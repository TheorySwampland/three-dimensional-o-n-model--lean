module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Joint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Combine the two optical variations before estimating
them. The resulting test is identically one, so that the local
mass has precisely the coefficient of the dilation identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Scalar

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Peak.Exchange

def contact (F : Frame) (w : Window) (t s : ℝ) :=
  exp (3*t) * singleMass F w.u 0 (Single.field F w t s 0) (Single.length t s 0)

theorem dilation_k (F : Frame) (w : Window) (t s : ℝ) :
    (∫ x, Seam.k F w t s x) =
      exp (3*t) * ∫ x, Single.kernel F w.u (Single.window w 0) (Single.length t s 0) x := by
  unfold Seam.k
  rw [integral_const_mul,Measure.integral_comp_smul,show Module.finrank ℝ (Point 2) = 3
    by simp [Point],abs_inv,abs_pow,abs_neg,abs_of_pos (exp_pos _),smul_eq_mul,
    ← mul_assoc,← exp_natCast_mul,← exp_neg,← exp_add]
  push_cast
  rw [show 6*t + -(3*t) = 3*t by ring]

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f) (t : ℝ) (hs : 0 < s)
include hν hρ hA hw hs

theorem directional (u v : ℝ) :
    let k := Single.kernel F w.u (Single.window w 0) (Single.length t s 0)
    let m := singleMass F w.u 0 (Single.field F w t s 0) (Single.length t s 0)
    let b := velocity t s u v 0
    Integrable (fun x => b x * k x) ∧ change F w t s u v = (∫ x, b x * k x) + b 0*m := by
  have hp := path_length t hs u v
  have hc : Continuous (move t s u v 0) :=
    hp.value.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (velocity t s u v 0) :=
    hp.slope.comp (continuous_const.prodMk continuous_id)
  rw [show move t s u v 0 = Single.length t s 0 by simp [move]] at hc
  exact distribution hν hρ hA (window hw).1 (window hw).2 hc hd w.u

theorem sum :
    change F w t s 1 0 + 2*change F w t s 0 1 =
      (∫ x, Single.kernel F w.u (Single.window w 0) (Single.length t s 0) x) +
        singleMass F w.u 0 (Single.field F w t s 0) (Single.length t s 0) := by
  let k := Single.kernel F w.u (Single.window w 0) (Single.length t s 0)
  have hv (x : Point 2) : velocity t s 1 0 0 x + 2*velocity t s 0 1 0 x = 1 := by
    simp only [velocity,zero_mul,add_zero,exp_zero,mul_one]
    ring
  obtain ⟨h₁,e₁⟩ := directional hν hρ hA hw t hs 1 0
  obtain ⟨h₂,e₂⟩ := directional hν hρ hA hw t hs 0 1
  have he : (∫ x, velocity t s 1 0 0 x*k x) + 2*(∫ x, velocity t s 0 1 0 x*k x) =
      ∫ x, k x := by
    rw [← integral_const_mul,← integral_add h₁ (h₂.const_mul 2)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change _ + 2*(_ * k x) = k x
    rw [← mul_assoc,← add_mul,hv,one_mul]
  rw [e₁,e₂]
  unfold k at he
  linear_combination he + singleMass F w.u 0 (Single.field F w t s 0)
    (Single.length t s 0) * hv 0

theorem dilation_identity :
    rate F w t s + dilation (Seam.P F w t) (slope F w t) s =
      contact F w t s + ∫ x, Seam.k F w t s x := by
  rw [dilation_k,contact,← mul_add,add_comm (singleMass ..),← sum hν hρ hA hw t hs]
  unfold rate dilation slope
  field_simp
  ring

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
