module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Pickup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Return from the normalized record to the actual detector
velocity. A single inverse spacing is enough for translations
and rotations simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Chain.Detector (joint)
open Response.Probe (Sample Bounds normal)
open Equator.Trace.Source.Local.Report (mark mark_square markCost noise_eq noiseCost)
open Selection.Observation.Estimate.Ward
open scoped Classical

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {T : Grid.Table I} {A : Finset Site} {L h a B : ℝ}
    {V : I → Chain.Label → Fin 2 → Observable} {n : ℕ}

open Chain (cost)
open QFTInfra.Foundation

theorem physical (hν : IsFreeBoundaryState betaChi ν)
    (ht : Bounds ν h a B T) {s : Spacing} {w E : ℝ}
    (hs : Response.Support.Inside T s h)
    (hh : 0 < h) (hh' : h ≤ 1) (ha : 0 < a) (hB : 1 ≤ B) (hw : 8*h ≤ w)
    (hx : WallTest r X) (hL : 0 < L) (i : I) (b : Chain.Label)
    (e : Fin n ↪ I × Fin 2) (c : ℝ)
    (he : Endpoint.tv ν T.signal (Response.Support.inner s (T.pos i) w) (cubeWall r) ≤ E) :
    |(∫ p, rawScore T.signal T.velocity i b p * mark T e c p * X p.1 ∂(joint ν I).toMeasure) -
      (∫ p, sampledScore ν T.signal T.velocity i b p * mark T e c p * X p.1
        ∂(joint ν I).toMeasure)| ≤
      h⁻¹ * (L*E + 2*energy a B c n/L) := by
  have hloc := hs.normal.near (i := i) hw
    (show ‖T.pos i - T.pos i‖ ≤ w by rw [sub_self,norm_zero]; linarith) b
  have hp := marked_gap hν ht ha hB ht.velocity i b e c hloc hx hL
  have hcost : h ≤ cost h b := by unfold cost; split <;> first | exact hh' | exact le_rfl
  have h₀ : 0 < cost h b := hh.trans_le hcost
  have h₁ (p : Sample I) : rawScore T.signal (normal T h).velocity i b p =
      cost h b * rawScore T.signal T.velocity i b p := by
    simp only [rawScore_eq,normal,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  have h₂ (p : Sample I) : sampledScore ν T.signal (normal T h).velocity i b p =
      cost h b * sampledScore ν T.signal T.velocity i b p :=
    Response.Probe.normal_one ν T h i b p
  simp only [h₁,h₂,mul_assoc,integral_const_mul] at hp
  rw [← mul_sub,abs_mul,abs_of_pos h₀] at hp
  rw [← div_eq_inv_mul,le_div_iff₀ hh,mul_comm]
  refine (mul_le_mul_of_nonneg_right hcost (abs_nonneg _)).trans ?_
  simp only [mul_assoc]
  exact hp.trans (add_le_add (mul_le_mul_of_nonneg_left he hL.le) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
