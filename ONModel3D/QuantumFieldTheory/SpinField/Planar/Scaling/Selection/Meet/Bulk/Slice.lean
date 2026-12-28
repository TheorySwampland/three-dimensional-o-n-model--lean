module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Localization
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spatial weight of degree three pays for all the letters
in a cube. Adjacent projected gradients can be estimated using
only the corresponding second-moment increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Reading.Orbit Fisher Erase Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {q : Letters A} {b : ℕ} {K : Channel b A}
    (Q : Sample B q) (a d : A) (f : E) {m : ℕ} {κ : ℝ}

def localRead (n : ℕ) (x : ↥(cubes.box n) → A) := Q.average (cubes.box n) x f

def trunc (n : ℕ) := vector a d (localRead Q f n) q

theorem trunc_zero : trunc Q a d f 0 = 0 := by
  apply (vector_eq_zero _ _ _ Q.positive).mpr
  intro x
  simp [root,cubes.start]

theorem count (hm : 3 ≤ m) (n : ℕ) :
    ((box n).card : ℝ) ≤ 8 * Orbit.weight m (n+1) := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card,Orbit.weight]
  push_cast
  calc
    _ ≤ (2*((n:ℝ)+1+1))^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 8 * ((n:ℝ)+1+1)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) hm) (by norm_num)

theorem embed (U : Finset Site) (g : (↥U → A) → ℝ) :
    Q.embed (B.expand U g) = (Hilbert.tests q).expand U g := by
  simp only [Tests.expand,map_sum,map_smul,Q.word]
  rfl

theorem increment (hp : Homogeneous q) (hk : K.push q = q)
    (hκ : 0 < κ) (hl : Floor K κ) (hm : 3 ≤ m) (n : ℕ) :
    ‖trunc Q a d f (n+1) - trunc Q a d f n‖ ≤
      8 * (1 + (Real.sqrt κ)⁻¹) * Q.amount cubes (Orbit.weight m) f (n+1) := by
  let h := cubes.increase (Nat.le_succ n)
  let u := localRead Q f (n+1) - localRead Q f n ∘ project h
  have hu : Q.slice cubes (n+1) f = B.expand (cubes.box (n+1)) u := by
    rw [Sample.slice,_root_.sub_apply,Sample.localize_apply,Sample.localize_apply,
      Sample.projection,Sample.projection,B.expand_refine h,B.expand_sub]
    rfl
  have he : trunc Q a d f (n+1) - trunc Q a d f n = vector a d u q := by
    unfold trunc u
    rw [vector_diff,vector_refine a d _ Q.positive h]
  rw [he,Sample.amount,hu,embed]
  refine (vector_bound a d u hp Q.positive hk hκ hl).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right (count hm n) ?_) ?_
  · positivity
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
