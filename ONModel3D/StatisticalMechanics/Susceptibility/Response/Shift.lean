module

public import ONModel3D.StatisticalMechanics.Susceptibility.Response.Definition

/-! Write the homogeneous and background responses as sums over displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Response

open Finset Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (torusKernel fieldKernel)
open Window (level radius gradient)
open Torus (frame)
open scoped Topology

variable {N : ℕ+} {i j k l : Fin N} {D β h ε w v s B C : ℝ} {L : Side} {n a : ℕ}

variable {T : Cube L → Cube L → ℝ} {K : Cube L → ℝ}

theorem near_shift (ht : ∀ x y, T x y = K (y-x)) (n : ℕ) :
    near n T = volume L * J n K := by
  have e (x : Cube L) : (∑ y, Scale.weight n (Kernel.lift (y-x)) * T x y) = J n K := by
    simp only [ht]
    exact Torus.sum_translate x (fun z => Scale.weight n (Kernel.lift z) * K z)
  rw [near]
  simp only [e, sum_const, card_univ, nsmul_eq_mul]

theorem far_shift (ht : ∀ x y, T x y = K (y-x)) (n : ℕ) :
    far n T = volume L * tailSq n K := by
  have e (x : Cube L) : (∑ y, if n < radius (y-x) then T x y ^ 2 else 0) = tailSq n K := by
    simp only [ht]
    exact Torus.sum_translate x (fun z => if n < radius z then K z ^ 2 else 0)
  rw [far]
  simp only [e, sum_const, card_univ, nsmul_eq_mul]

theorem form_shift (ht : ∀ x y, T x y = K (y-x)) (b φ : ZMod L.val → ℝ) :
    form b φ T = ∑ d, (∑ x : Cube L, Profile.increment b φ (d 0) (x 0)) * K d := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y : Cube L =>
    b (x 0) * b (y 0) * T x y * (φ (x 0) - φ (y 0))^2)]
  refine sum_congr rfl fun y _ => ?_
  change b (x 0) * b ((x+y) 0) * T x (x+y) * (φ (x 0) - φ ((x+y) 0))^2 = _
  rw [ht, show x+y-x = y by abel, Profile.increment, Pi.add_apply]
  ring

theorem form_smul (b φ : ZMod L.val → ℝ) (v : ℝ) :
    form (v • b) φ T = v^2 * form b φ T := by
  simp only [form,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

def axisMoment (K : Cube L → ℝ) : ℝ := ∑ d, (level (d 0):ℝ)^2 * K d

def shell (a : ℕ) (K : Cube L → ℝ) : ℝ :=
  ∑ d, if 8*a ≤ level (d 0) ∧ level (d 0) < 16*a then K d else 0

theorem plain_lower (ht : ∀ x y, T x y = K (y-x)) (hk : 0 ≤ K) :
    volume L * axisMoment K ≤ 72 * form 1 Profile.plain T := by
  rw [axisMoment, form_shift ht]
  simp only [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hk d)
  simp only [Profile.increment,Pi.one_apply,one_mul]
  exact Profile.plain_cube d

theorem band_lower [NeZero (64*a)] (hd : 64*a ∣ L.val) (hw : 0 ≤ w) (hwa : w ≤ a)
    (hε : 0 ≤ ε) (ht : ∀ x y, T x y = K (y-x)) (hk : 0 ≤ K) :
    volume L * w^2 * shell a K ≤
      32 * form (Profile.pull hd (Profile.probe a ε)) (Profile.pull hd (Profile.ramp a w)) T := by
  rw [shell, form_shift ht]
  simp only [mul_sum]
  refine sum_le_sum fun d _ => ?_
  split_ifs with h
  · rw [← mul_assoc 32]
    exact mul_le_mul_of_nonneg_right (Profile.band_cube hd hw hwa hε d h) (hk _)
  rw [mul_zero]
  have hb : 0 ≤ Profile.pull hd (Profile.probe a ε) := by
    intro x
    unfold Profile.pull Profile.probe
    split <;> simp [hε]
  exact mul_nonneg (by norm_num) (mul_nonneg
    (sum_nonneg fun x _ => Profile.increment_nonneg hb _ _ _) (hk _))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Response
end
