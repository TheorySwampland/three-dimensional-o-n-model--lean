module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Interior.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quarter continuation of a real standard vector is approximated by a finite linear combination of its modular orbit with times in [-1,1]. The exponential price is absolute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Set
open scoped InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → H} {x y v w : H} {B t k : ℝ} {a : ℂ}

open UniqueCFT.Modular (unitary Graph)
open UniqueCFT.Modular.Logarithm (power power_analytic power_real power_le)
open UniqueCFT.Modular.Borchers (strip)
variable [CompleteSpace H] {S : StandardSubspace H}

theorem interior_at (hx : x ∈ S.toClosedSubmodule) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (t : Fin n → ℝ), (∀ i, |t i| ≤ 1) ∧
      (∑ i, ‖a i‖) ≤ Real.exp (Interior.rate*k) ∧
      ‖Quarter.along S x (π/2) - ∑ i, a i • unitary S (t i) x‖ ≤ ‖x‖ * Real.exp (-k) := by
  by_cases hz : x = 0
  · refine ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simpa using (Real.exp_pos (Interior.rate*k)).le,?_⟩
    have he := Interior.along_le hx
    simpa [hz] using he
  have hh : ‖x‖ * Real.exp (-2*k) < ‖x‖ * Real.exp (-k) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith only [hk])) (norm_pos_iff.mpr hz)
  obtain ⟨p,hp,he⟩ := Interior.close hx hk
  obtain ⟨_,⟨n,a,t,ht,ha,rfl⟩,hf⟩ := Metric.mem_closure_iff.mp hp _ (sub_pos.mpr hh)
  rw [dist_eq_norm] at hf
  exact ⟨n,a,t,ht,ha,(norm_sub_le_norm_sub_add_norm_sub _ p _).trans
    (by linarith only [he,hf])⟩

theorem interior (S : StandardSubspace H) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ S.toClosedSubmodule, ∀ k : ℝ, 1 ≤ k →
      ∃ (n : ℕ) (a : Fin n → ℂ) (t : Fin n → ℝ), (∀ i, |t i| ≤ 1) ∧
        (∑ i, ‖a i‖) ≤ Real.exp (A*k) ∧
        ‖Quarter.along S x (π/2) - ∑ i, a i • unitary S (t i) x‖ ≤ ‖x‖ * Real.exp (-k) :=
  ⟨Interior.rate,Interior.rate_ge,fun _ hx _ hk => interior_at hx hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
