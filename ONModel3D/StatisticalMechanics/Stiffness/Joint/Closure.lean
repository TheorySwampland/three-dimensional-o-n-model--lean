module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Recursion
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Helmholtz

/-! Curls and gradients of compactly supported tests are dense in the square norm, so
a linear functional bounded in this norm is determined by them. The local rotation
identity gives the contraction rule for gradients and the tiles give it for curls,
hence it holds for every current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

/-- A functional bounded in the square norm vanishes if it vanishes on curls and gradients. -/
theorem eq_zero_of_curl_grad (F : (Fin 3 → RealTest) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u, Compact u → F u ^ 2 ≤ C * dot u u) (h1 : ∀ h, Compact h → F (curl h) = 0)
    (h2 : ∀ g : RealTest, HasCompactSupport (⇑g) → F (grad g) = 0) {u : Fin 3 → RealTest}
    (hu : Compact u) : F u = 0 := by
  refine pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h, g, hh, hg, hd⟩ := exists_curl_add_grad u hu (div_pos hε (by positivity : 0 < C + 1))
  have hw : Compact (u - curl h - grad g) := fun i => by
    have h3 : (⇑((u - curl h - grad g) i) : Point 2 → ℝ) =
        ⇑(u i) - ⇑(curl h i) - ⇑(grad g i) := rfl
    rw [h3]
    exact ((hu i).sub (compact_curl hh i)).sub (compact_grad hg i)
  have h4 : F u = F (u - curl h - grad g) := by
    rw [map_sub, map_sub, h1 h hh, h2 g hg, sub_zero, sub_zero]
  rw [h4, zero_add]
  refine (hb _ hw).trans ((mul_le_mul_of_nonneg_left hd.le hC).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith only [hε, hC]

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} {S : System 𝒜 κ c m}

/-- Pair the current with a fixed observable. -/
def against (S : System 𝒜 κ c m) (a : 𝒜) : (Fin 3 → RealTest) →ₗ[ℝ] ℝ :=
  S.mean ∘ₗ LinearMap.mulRight ℝ a ∘ₗ S.field ∘ₗ cur

theorem against_apply (a : 𝒜) (u : Fin 3 → RealTest) :
    S.against a u = S.mean (S.field (cur u) * a) := rfl

theorem exists_against_bound (S : System 𝒜 κ c m) : ∃ C : ℝ, 0 < C ∧
    ∀ (a : 𝒜) (u : Fin 3 → RealTest), Compact u → S.against a u ^ 2 ≤ C * S.mean (a^2) * dot u u := by
  obtain ⟨C, hC, h⟩ := S.current_bound 1
  refine ⟨C, hC, fun a u hu => (S.mean_mul_sq_le _ _).trans ?_⟩
  have h1 := h u hu
  rw [mul_one, pow_one] at h1
  refine (mul_le_mul_of_nonneg_right h1 (S.mean_sq_nonneg' a)).trans_eq ?_
  ring

theorem against_grad {g : RealTest} (hg : HasCompactSupport (⇑g)) {v : Test} (hv : Compact v)
    (n : ℕ) : S.against (S.field v ^ (n+1)) (grad g) =
      (n+1 : ℕ) * variation c m g v * S.mean (S.field v ^ n) := by
  have h := S.ward g hg (Finset.univ : Finset (Fin (n+1))) (fun _ => v) fun _ => hv
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), Nat.add_sub_cancel, Finset.sum_const,
    nsmul_eq_mul] at h
  rw [against_apply, h, mul_assoc]

/-- A current is contracted once with every factor of a power of a field. -/
theorem current_recursion (hp : PairFactors S) {u : Fin 3 → RealTest} (hu : Compact u) {v : Test}
    (hv : Compact v) (n : ℕ) : S.mean (S.field (cur u) * S.field v ^ (n+1)) =
      (n+1 : ℕ) * S.mean (S.field (cur u) * S.field v) * S.mean (S.field v ^ n) := by
  let t : ℝ := (n+1 : ℕ) * S.mean (S.field v ^ n)
  have he (w) : (S.against (S.field v ^ (n+1)) - t • S.against (S.field v)) w =
      S.against (S.field v ^ (n+1) - t • S.field v) w := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, against_apply, mul_sub, map_sub,
      mul_smul_comm, map_smul]
  obtain ⟨C, hC, hb⟩ := exists_against_bound S
  have h := eq_zero_of_curl_grad (S.against (S.field v ^ (n+1)) - t • S.against (S.field v))
    (mul_nonneg hC.le (S.mean_sq_nonneg' (S.field v ^ (n+1) - t • S.field v)))
    (fun w hw => by
      rw [he]
      exact hb _ w hw)
    (fun h hh => by
      have h1 := curl_recursion hp hh hv n
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, against_apply, h1, smul_eq_mul, t]
      ring)
    (fun g hg => by
      have h1 := against_grad (S := S) hg hv n
      have h2 := against_grad (S := S) hg hv 0
      simp only [zero_add, pow_one, pow_zero, S.mean_one, Nat.cast_one, one_mul, mul_one] at h2
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, h1, h2, smul_eq_mul, t]
      ring) hu
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, against_apply, smul_eq_mul, t] at h
  linarith only [h]

theorem current_mean {u : Fin 3 → RealTest} (hu : Compact u) : S.mean (S.field (cur u)) = 0 := by
  obtain ⟨C, hC, hb⟩ := exists_against_bound S
  have h := eq_zero_of_curl_grad (S.against 1)
    (mul_nonneg hC.le (S.mean_sq_nonneg' 1)) (hb 1)
    (fun h hh => by
      have h1 := S.separated hh (Fin.elim0 : Fin 0 → Test) (fun i => i.elim0) fun i => i.elim0
      rwa [Finset.univ_eq_empty, Finset.prod_empty] at h1)
    (fun g hg => by
      have h1 := S.ward g hg (∅ : Finset (Fin 0)) Fin.elim0 fun i => i.elim0
      rwa [Finset.prod_empty, Finset.sum_empty] at h1) hu
  rwa [against_apply, mul_one] at h

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
