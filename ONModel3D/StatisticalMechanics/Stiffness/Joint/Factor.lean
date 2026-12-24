module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactResult
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactSpin
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Gaussian
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Covariance

/-! The contact estimates of one pair give the factorization used on each tile, so
every joint field has the moments of a centered Gaussian variable with the variance
of the covariance form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m a : ℝ} (S : System 𝒜 κ c m)

theorem curl_spin {h : Fin 3 → RealTest} (hh : Compact h) {f : RealTest}
    (hf : HasCompactSupport (⇑f)) : S.mean (S.field (cur (curl h)) * S.field (spin f)) = 0 := by
  have h1 := S.spin_contact hh hf (v := (Fin.elim0 : Fin 0 → Test)) (fun i => i.elim0)
    fun i => i.elim0
  rwa [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1

theorem pairFactors : PairFactors S := by
  intro h hh w hw n v hv hd
  have h1 := S.current_contact (u := currentPart w) hh (fun i => hw (some i)) hv hd
  have h2 := S.spin_contact hh (hw none) hv hd
  have h3 : S.field w = S.field (cur (currentPart w)) + S.field (spin (w none)) := by
    rw [← map_add]
    exact congrArg S.field (eq_cur_add_spin w)
  have h4 : S.mean (S.field (cur (curl h)) * S.field w) = κ * dot (curl h) (currentPart w) := by
    rw [h3, mul_add, map_add, S.transverse h (currentPart w) hh fun i => hw (some i),
      S.curl_spin hh (hw none), add_zero]
  rw [h4, h3, mul_add, add_mul, map_add, h1, h2, add_zero]

/-- Moments of every joint field. -/
theorem gaussian (ha : ∀ f g : RealTest, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
      S.mean (S.field (spin f) * S.field (spin g)) = a * newtonPair f g) {v : Test}
    (hv : Compact v) : S.mean (S.field v) = 0 ∧ ∀ n : ℕ, S.mean (S.field v ^ (n+2)) =
      (n+1 : ℝ) * covariance κ c m a v v * S.mean (S.field v ^ n) := by
  obtain ⟨h1, h2⟩ := gaussian_recursion S.pairFactors hv
  refine ⟨h1, fun n => ?_⟩
  rw [h2, sq (S.field v), pair_joint (fun h hh f hf => S.curl_spin hh hf) ha hv hv]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end
