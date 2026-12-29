module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common polynomial cost for the first three response tensors.
The positive-window inputs are exactly the tilted moment estimates.
The power eight also covers the affine Taylor remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical NonGaussian MeasureTheory Set
open Collision (Window)
open Probe (mean covariance cumulant rawMoment partition field)

variable {Q : FieldLaw 2} {q f g k : RealTest} {R A B C : ℝ}

structure Positive (Q : FieldLaw 2) (q : RealTest) (D Z : ℝ) : Prop where
  one : ∀ {f : RealTest} {a : ℝ}, 0 < a → Cost Q (D*a) f → |mean Q q f| ≤ Z*a
  two : ∀ {f g : RealTest} {a b : ℝ}, 0 < a → 0 < b → Cost Q (D*a) f → Cost Q (D*b) g →
    |covariance Q q f g| ≤ Z*a*b
  three : ∀ {f g k : RealTest} {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
    Cost Q (D*a) f → Cost Q (D*b) g → Cost Q (D*c) k → |cumulant Q q f g k| ≤ Z*a*b*c

theorem positive : ∃ K : ℝ, 0 < K ∧ ∀ {Q : FieldLaw 2} {q : RealTest} {D : ℝ},
    FirstZero.RegularLaw Q → Cost Q D q → 1 ≤ D → 1 ≤ partition Q q →
    Positive Q q D (K*D^8) := by
  obtain ⟨X,hX,h₁⟩ := Probe.rawMoment_bound 1 (by decide)
  obtain ⟨Y,hY,h₂⟩ := Probe.rawMoment_bound 2 (by decide)
  obtain ⟨W,hW,h₃⟩ := Probe.cumulant_bound
  let K := X + Y + X^2 + W + 1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro Q q D hr hq hD hZ
  have hd := zero_lt_one.trans_le hD
  have he {f : RealTest} {a : ℝ} (ha : 0 < a) (hf : Cost Q (D*a) f) :
      |mean Q q f| ≤ X*D*(D*a) := by
    simpa [rawMoment,mean] using h₁ hr hq.1 hq.2 hD hZ [(f,D*a)] rfl
      (by simpa using hf.1) (by simpa using mul_pos hd ha) (by simpa using hf.2)
  have hx {u : ℝ} {n : ℕ} (hu : 0 ≤ u) (hv : u ≤ K) (hn : n ≤ 8) :
      u*D^n ≤ K*D^8 := mul_le_mul hv (pow_le_pow_right₀ hD hn) (by positivity)
        (hu.trans hv)
  constructor
  · intro f a ha hf
    refine (he ha hf).trans ?_
    rw [show X*D*(D*a) = X*D^2*a by ring]
    exact mul_le_mul_of_nonneg_right (hx hX (by unfold K; nlinarith) (by decide)) ha.le
  · intro f g a b ha hb hf hg
    have hv : |rawMoment Q q [f,g]| ≤ Y*D^2*(D*a*(D*b)) := by
      simpa using h₂ hr hq.1 hq.2 hD hZ [(f,D*a),(g,D*b)] rfl
        (by simp [hf.1,hg.1]) (by simp [mul_pos hd ha,mul_pos hd hb])
        (by simp [hf.2,hg.2])
    rw [Probe.covariance_eq_rawMoment]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ Y*D^2*(D*a*(D*b)) + X*D*(D*a)*(X*D*(D*b)) := add_le_add hv
        (mul_le_mul (he ha hf) (he hb hg) (abs_nonneg _) (by positivity))
      _ = (Y+X^2)*D^4*a*b := by ring
      _ ≤ K*D^8*a*b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hx (by positivity) (by unfold K; linarith) (by decide)) ha.le) hb.le
  · intro f g k a b c ha hb hc hf hg hk
    have hy := h₃ hr hq.1 hf.1 hg.1 hk.1 hq.2 hf.2 hg.2 hk.2 hD (mul_pos hd ha)
      (mul_pos hd hb) (mul_pos hd hc) hZ
    refine hy.trans ?_
    rw [show W*D^3*(D*a)*(D*b)*(D*c) = W*D^6*a*b*c by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hx hW (by unfold K; nlinarith) (by decide)) ha.le) hb.le) hc.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
