module

public import UniqueCFT.Analysis.Modular.Projection
import Mathlib.Tactic.Ring

/-!
# The one-leg variational test

The gain of the full real space over the one-leg space is a squared
distance. The test on each side can be restricted to a dense set of
vectors, possibly in a different Hilbert space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open UniqueCFT.Modular ClosedSubmodule
open scoped InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A self-adjoint trial vector is paired with the source over the reals. -/
def score (x y : H) : ℝ := 2 * ⟪x, y⟫_ℝ - ‖y‖ ^ 2

def optimum (x : H) (D : Set H) : ℝ := ⨆ y : D, score x y

theorem score_isometry (U : H →ₗᵢ[ℂ] E) (x y : H) : score (U x) (U y) = score x y := by
  rw [score, score, inner_real_eq_re_inner, inner_real_eq_re_inner, U.inner_map_map, U.norm_map]

variable [CompleteSpace H] [CompleteSpace E] {K : ClosedSubmodule ℝ H}
    {L : ClosedSubmodule ℝ E} {D : Set H} {P : Set E}

theorem score_eq (x : H) {y : H} (hy : y ∈ K) :
    score x y = ‖proj K x‖ ^ 2 - ‖proj K x - y‖ ^ 2 := by
  rw [score, norm_sub_sq_real, proj_symm, proj_eq_self.mpr hy]
  ring

theorem score_proj (x : H) (K : ClosedSubmodule ℝ H) :
    score x (proj K x) = ‖proj K x‖ ^ 2 := by
  rw [score_eq x (proj_mem K x), sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]

theorem optimum_eq (x : H) (hD : closure D = (K : Set H)) :
    optimum x D = ‖proj K x‖ ^ 2 := by
  have hm : D ⊆ (K : Set H) := hD ▸ subset_closure
  have hp : proj K x ∈ closure D := hD.symm ▸ proj_mem K x
  have : Nonempty D := Set.nonempty_coe_sort.mpr (closure_nonempty_iff.mp ⟨_, hp⟩)
  have ub (y : D) : score x y ≤ ‖proj K x‖ ^ 2 := by
    rw [score_eq x (show y.val ∈ K from hm y.property)]
    exact sub_le_self _ (sq_nonneg _)
  refine le_antisymm (ciSup_le ub) ?_
  rw [← score_proj]
  have hc : IsClosed {y : H | score x y ≤ optimum x D} :=
    isClosed_le (by unfold score; fun_prop) continuous_const
  refine closure_minimal ?_ hc hp
  intro y hy
  exact le_ciSup (f := fun z : D => score x z)
    ⟨_, Set.forall_mem_range.mpr ub⟩ ⟨y, hy⟩

/-- Pythagoras for a complex-linear isometric inclusion of the smaller
real subspace. No cyclicity is needed for either projection. -/
theorem projection_gap (U : H →ₗᵢ[ℂ] E)
    (hu : ∀ y ∈ K, U y ∈ L) (x : H) :
    ‖proj L (U x)‖ ^ 2 = ‖proj K x‖ ^ 2 + ‖proj L (U x) - U (proj K x)‖ ^ 2 := by
  have he := score_eq (U x) (hu _ (proj_mem K x))
  rw [score_isometry, score_proj] at he
  exact (eq_add_of_sub_eq' he.symm).trans (add_comm _ _)

theorem no_gain_iff (U : H →ₗᵢ[ℂ] E) (hu : ∀ y ∈ K, U y ∈ L) (x : H)
    (hD : closure D = (K : Set H)) (hP : closure P = (L : Set E)) :
    (∀ y ∈ P, score (U x) y ≤ optimum x D) ↔ proj L (U x) = U (proj K x) := by
  rw [optimum_eq x hD]
  constructor
  · intro h
    have hc : IsClosed {y : E | score (U x) y ≤ ‖proj K x‖ ^ 2} :=
      isClosed_le (by unfold score; fun_prop) continuous_const
    have hp : proj L (U x) ∈ closure P := hP.symm ▸ proj_mem L (U x)
    have he : score (U x) (proj L (U x)) ≤ ‖proj K x‖ ^ 2 :=
      closure_minimal (fun _ hy => h _ hy) hc hp
    rw [score_proj, projection_gap U hu, add_le_iff_nonpos_right] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))))
  · intro h y hy
    have hy' : y ∈ L := show y ∈ (L : Set E) from hP ▸ (subset_closure hy : y ∈ closure P)
    rw [score_eq _ hy', h, U.norm_map]
    exact sub_le_self _ (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
