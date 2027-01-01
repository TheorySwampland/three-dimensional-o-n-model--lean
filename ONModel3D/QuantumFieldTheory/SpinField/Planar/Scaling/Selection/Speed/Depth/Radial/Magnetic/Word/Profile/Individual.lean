module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Channel

/-! A fixed moment of a single linear input envelope gives all
three channel moments through the requested order. The only
power loss depends on the order and the requested moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open scoped Classical

open Arm (Ordinary Graded)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k j : ℕ} (U : Ordinary X)

theorem individual (hj : j ≤ k) (r : ℝ) (x : X) (d : ℕ) {B : ℝ}
    (h : ∀ i ∈ U.legs.insertNone, ∑ o ∈ U.atoms, U.q o *
      gauge U k (r^2 • x) o i ^ (degree k*d) ≤ B) :
    (U.table x).Individual r j d (rootCost k^(degree k*d) * B) := by
  intro i hi t
  have hc : 0 ≤ rootCost k := le_trans (by norm_num) (four_le k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i hi) (pow_nonneg hc _))
  rw [mul_sum]
  refine sum_le_sum fun o ho => ?_
  have hp := direction_le (channel_graded U ho hi t) hj (r^2) x
  have hb := hp.trans (channel_bound U (k := k) (r^2 • x) o i t)
  rw [mul_left_comm,← mul_pow,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (U.right o ho)

open Real

theorem envelope {B K ε : ℝ} (hb : 1 ≤ B) (hK : 1 ≤ K) (he : 0 < ε) (k : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ (J : ℕ) (U : Ordinary X) (x : X), U.legs.card ≤ J →
      Subword U.atoms U.q U.legs (fun o i => |coeff 0 (U.input o i x).forecast.f|) B →
      (∀ i ∈ U.legs.insertNone, ∑ o ∈ U.atoms, U.q o *
        gauge U k x o i ^ (degree k*(4*k)) ≤ K * exp (ε*J)) →
      |coeff k (U.series x)| ≤ A * exp (ε*J) * (2*B)^(U.legs.card+1) := by
  have hc : 1 ≤ rootCost k := le_trans (by norm_num) (four_le k)
  obtain ⟨A,hA,h⟩ := Ordinary.coarse (X := X) hb
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc (n := degree k*(4*k))) hK) he k
  refine ⟨A,hA,fun J V x hl hs hg => h J V x hl hs fun j hj => ?_⟩
  rw [mul_assoc]
  exact individual V hj 1 x (4*k) (by simpa only [one_pow,one_smul] using hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
