module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Triple.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A fact about tests for all large orthogonal inversions descends to every positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple

open Critical
open Scalar (Test)

variable {Q : FieldLaw 2} {c Δ L b r : ℝ} {d : Scalar.Law Q c Δ} {w : ℂ}

theorem descend {X : Type*} (F : Test Q c → X)
    (h : ∀ (z : ℂ) {t : ℝ} (ht : 0 < t), L ≤ t → t^2+b^2 = ‖z-w‖^2 →
      ∀ a : Test Q c, F (a.circle d z ht) = F a)
    (n : ℕ) (z : ℂ) (hr : 0 < r) (hL : L ≤ 3^n*r) (he : r^2+b^2 = ‖z-w‖^2)
    (a : Test Q c) : F (a.circle d z hr) = F a := by
  induction n generalizing r z a with
  | zero => exact h z hr (by simpa only [pow_zero,one_mul] using hL) he a
  | succ n ih =>
    obtain ⟨t,ht,p,q,k,hk,hp,hq,hd,hg,hv,hz⟩ := poles hr he
    have h₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hm : L ≤ 3^n*t := by
      rw [pow_succ,mul_assoc] at hL
      exact hL.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    subst z
    subst r
    rw [← triple d a h₀ h₀ hd hg hk]
    exact (ih p h₀ hm hp _).trans ((ih q h₀ hm hq _).trans (ih p h₀ hm hp _))

theorem all_radius {X : Type*} (F : Test Q c → X)
    (h : ∀ (z : ℂ) {t : ℝ} (ht : 0 < t), L ≤ t → t^2+b^2 = ‖z-w‖^2 →
      ∀ a : Test Q c, F (a.circle d z ht) = F a)
    (z : ℂ) (hr : 0 < r) (he : r^2+b^2 = ‖z-w‖^2) (a : Test Q c) :
    F (a.circle d z hr) = F a := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (L/r) (by norm_num : (1:ℝ) < 3)
  exact descend F h n z hr ((div_lt_iff₀ hr).mp hn).le he a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple
end
