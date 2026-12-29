module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Wing.Series
import Mathlib.Tactic.Linarith

/-! Group the left wall advances in threes. A single telescoping
potential pays each group, independently of the number of walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Real Loop.Reverse.Bootstrap
open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {b R e T H A C : ℝ}

variable {f : ℝ → ℝ}

def Budget (S : Finset Sweep.Site → ℝ) (R e C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ A, R/10 ≤ A → ∃ H ≥ e, ∀ ε > (0:ℝ), ∀ᶠ T in atTop,
    W S T H 0 A (2*A) (Scale.Path.straight (e/A)) ≤ C * √(e/A) * (1 + future f A) + ε

variable (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hr : 0 < R) (hp : 0 < e) (hu : e ≤ R/1000)
    (hf : FiniteWeight f) (hm : MonotoneOn f (Ioi 0))
    (hL : ∀ r > (0:ℝ), 0 ≤ f r) (hC : 0 ≤ C) (hB : Budget S R e C f)

include hs he hr hp hu hB

theorem advance (ha : R/10 ≤ A) :
    broad S R e (R+2*A) - broad S R e (R+3*A) ≤ C * cost f e A := by
  obtain ⟨H,hH,h⟩ := hB A ha
  have ha' : 0 < A := by linarith only [hr,ha]
  have ht : e/A ≤ 1/100 := (div_le_iff₀ ha').mpr (by linarith only [hu,ha])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [cost,← mul_assoc]
  exact Wing.le hs he hr hp ha' ht hH (h ε hε)

include hf hm hL hC

theorem triple (ha : R/10 ≤ A) :
    broad S R e (R+2*A) - broad S R e (R+2*(27/8*A)) ≤
      32*C * cost f e A - 32*C * cost f e (27/8*A) := by
  have ha' : 0 < A := by linarith only [hr,ha]
  have h₁ := advance hs he hr hp hu hB ha
  have h₂ := advance hs he hr hp hu hB (show R/10 ≤ 3/2*A by linarith only [hr,ha])
  have h₃ := advance hs he hr hp hu hB (show R/10 ≤ 3/2*(3/2*A) by linarith only [hr,ha])
  rw [show (3:ℝ)*A = 2*(3/2*A) by ring] at h₁
  rw [show (3:ℝ)*(3/2*A) = 2*(3/2*(3/2*A)) by ring] at h₂
  rw [show (3:ℝ)*(3/2*(3/2*A)) = 2*(27/8*A) by ring] at h₃
  have hg := growth hf hm hL ha' hp
  have hg' := growth hf hm hL (by positivity : 0 < 3/2*A) hp
  have hd := decay hf hm hL ha' hp
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hg hC,
    mul_le_mul_of_nonneg_left hg' hC,mul_le_mul_of_nonneg_left hd hC,
    mul_nonneg hC (positive hf hL ha' e)]

theorem sum :
    broad S R e (6*R/5) - full S R e ≤ 400*C * √(e/R) * (1 + future f R) := by
  let a (n : ℕ) := (27/8:ℝ)^n * (R/10)
  have ha (n : ℕ) : R/10 ≤ a n :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 27/8))
  have heq (n : ℕ) : a (n+1) = 27/8*a n := by
    unfold a
    rw [pow_succ]
    ring
  have hb (n : ℕ) : broad S R e (6*R/5) - broad S R e (R+2*a n) ≤
      32*C*cost f e (R/10) - 32*C*cost f e (a n) := by
    induction n with
    | zero =>
      rw [show a 0 = R/10 by simp [a],show 6*R/5 = R+2*(R/10) by ring,sub_self,sub_self]
    | succ n ih =>
      rw [heq]
      linarith only [ih,triple hs he hr hp hu hf hm hL hC hB (ha n)]
  have ht : Tendsto a atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 27/8)).atTop_mul_const
      (by positivity)
  have ht' : Tendsto (fun n => R+2*a n) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith only [hr,ha n]) ht
  have hl := (tendsto_const_nhds (x := broad S R e (6*R/5))).sub
    ((full_tendsto hs he R e).comp ht')
  refine le_of_tendsto hl (.of_forall fun n => ?_)
  have hn := positive hf hL (show 0 < a n by linarith only [hr,ha n]) e
  have hi := initial hf hm hL hr hp
  rw [mul_assoc (400*C)]
  change _ ≤ 400*C * cost f e R
  refine (hb n).trans ?_
  linarith only [mul_nonneg hC hn,mul_le_mul_of_nonneg_left hi hC,
    mul_nonneg hC (positive hf hL hr e)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing
end
