module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Model
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip
import Mathlib.Tactic

/-! Independent reflections of a single spin coordinate on a shell,
center/weaker.md, (1) and (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

variable {V : Type} {N : ℕ+} {b d : Fin N}

/-- Independently change the signs of the `b` coordinate. -/
def flip (b : Fin N) (ε : V → ℤˣ) (y : V → SpinSpace N) (i : V) : SpinSpace N :=
  Sign.isometry b (ε i) (y i)

/-- An observable invariant under all changes of sign in the `b` coordinate. -/
def Blind (b : Fin N) (g : (V → SpinSpace N) → ℝ) : Prop := ∀ ε y, g (flip b ε y) = g y

theorem flip_eq (b : Fin N) (ε : V → ℤˣ) (y : V → SpinSpace N) (i : V) :
    flip b ε y i b = Sign.unit (ε i) * y i b := by
  simp [flip, Sign.isometry_apply]

theorem flip_ne (ε : V → ℤˣ) (y : V → SpinSpace N) (i : V) (hdb : d ≠ b) :
    flip b ε y i d = y i d := by
  simp [flip, Sign.isometry_apply, hdb]

theorem flip_sq (b : Fin N) (ε : V → ℤˣ) (y : V → SpinSpace N) (i : V) :
    (flip b ε y i b) ^ 2 = (y i b) ^ 2 := by
  rw [flip_eq, mul_pow, Sign.unit_sq, one_mul]

theorem joined_flip (b : Fin N) (ε : V → ℤˣ) (r : V → ℝ) (σ : V → Spin N) :
    joined (r, Sign.flip b ε σ) = flip b ε (joined (r, σ)) := by
  funext i
  simp only [flip, joined, Sign.flip_eq, map_smul]
  rfl

def coord (b : Fin N) (y : V → SpinSpace N) (i : V) : ℝ := y i b

theorem continuous_coord (b : Fin N) : Continuous (coord (V := V) b) := by
  unfold coord
  fun_prop

theorem coord_flip (b : Fin N) (ε : V → ℤˣ) (y : V → SpinSpace N) :
    coord b (flip b ε y) = Wick.signed ε (coord b y) := funext (flip_eq b ε y)

theorem coord_flip_ne (hbd : b ≠ d) (ε : V → ℤˣ) (y : V → SpinSpace N) :
    coord b (flip d ε y) = coord b y := funext fun i => flip_ne ε y i hbd

variable [Fintype V] {J : V → V → ℝ} {h : V → SpinSpace N}

/-- Part of the action remaining after removing the `b` interaction. -/
def body (J : V → V → ℝ) (h : V → SpinSpace N) (b : Fin N) (y : V → SpinSpace N) : ℝ :=
  action J h y - Wick.energy J (coord b y)

theorem continuous_body (J : V → V → ℝ) (h : V → SpinSpace N) (b : Fin N) :
    Continuous (body J h b) :=
  continuous_action.sub ((Wick.continuous_energy J).comp (continuous_coord b))

theorem body_blind (hb : ∀ i, h i b = 0) : Blind b (body J h b) := by
  intro ε y
  have he (z : V → SpinSpace N) :
      body J h b z = (∑ i, ∑ j, J i j *
        (⟪z i, z j⟫_ℝ - z i b * z j b)) / 2 + ∑ i, ⟪h i, z i⟫_ℝ := by
    simp only [body, action, Wick.energy, coord, mul_sub, Finset.sum_sub_distrib]
    ring
  have hi (i j : V) : ⟪flip b ε y i, flip b ε y j⟫_ℝ - flip b ε y i b * flip b ε y j b =
      ⟪y i, y j⟫_ℝ - y i b * y j b := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_erase_add _ _ (Finset.mem_univ b) |>.symm,
      Finset.sum_erase_add _ (fun k => ⟪y i k, y j k⟫_ℝ) (Finset.mem_univ b) |>.symm]
    have hr : ∑ k ∈ Finset.univ.erase b, ⟪flip b ε y i k, flip b ε y j k⟫_ℝ =
        ∑ k ∈ Finset.univ.erase b, ⟪y i k, y j k⟫_ℝ :=
      Finset.sum_congr rfl fun k hk => by rw [flip_ne _ _ _ (Finset.mem_erase.mp hk).1,
        flip_ne _ _ _ (Finset.mem_erase.mp hk).1]
    rw [hr]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hf (i : V) : ⟪h i, flip b ε y i⟫_ℝ = ⟪h i, y i⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = b
    · simp [hk, hb]
    rw [flip_ne _ _ _ hk]
  simp only [he, hi, hf]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
