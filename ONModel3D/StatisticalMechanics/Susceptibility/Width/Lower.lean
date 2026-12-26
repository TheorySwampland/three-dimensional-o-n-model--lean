module

public import ONModel3D.StatisticalMechanics.Susceptibility.Width.Product
public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Recursion

/-! The one-bond lower bound is uniform over compact positive intervals of
inverse temperatures and over field strengths at most one. In particular
the cube root of the second moment stays uniformly away from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width

open Filter PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad rad_step)
open Stiffness.Slab (torusKernel fieldKernel)

variable {N : ℕ+} {i j : Fin N} {β b B h : ℝ}

/-- A common positive lower bound on the nearest-neighbour correlation. -/
def minimum (N : ℕ+) (b B : ℝ) : ℝ := b * Real.exp (-B) * Torus.floor N B ^ 2

theorem minimum_pos (N : ℕ+) (hb : 0 < b) (B : ℝ) : 0 < minimum N b B :=
  mul_pos (mul_pos hb (Real.exp_pos _)) (pow_pos (Torus.floor_pos _ _) _)

theorem minimum_le (N : ℕ+) (hb : 0 < b) (hβ : β ∈ Set.Icc b B) :
    minimum N b B ≤ β * Real.exp (-β) * Torus.floor N β ^ 2 := by
  have h0 := hb.trans_le hβ.1
  have h1 := h0.trans_le hβ.2
  have ht : Torus.floor N B ≤ Torus.floor N β := by
    unfold Torus.floor
    rw [abs_of_pos (by positivity : 0 < 6 * B), abs_of_pos (by positivity : 0 < 6 * β)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hβ.2]))
      (by positivity)
  exact mul_le_mul
    (mul_le_mul hβ.1 (Real.exp_le_exp.mpr (neg_le_neg hβ.2)) (Real.exp_pos _).le h0.le)
    (pow_le_pow_left₀ (Torus.floor_pos _ _).le ht _) (sq_nonneg _) (by positivity)

theorem torus_lower (hN : 3 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (L : Side) (d : Fin 3) :
    β * Real.exp (-β) * Torus.floor N β ^ 2 ≤
      torusKernel i j β h (project L) (project L (Infrared.step d)) := by
  obtain ⟨k, hik, hjk⟩ := Kernel.third hN i j
  let G := Torus.homogeneous i j k hij hik hjk hβ
  have hu := neighbor (Torus.frame G L) (f := fun _ => h) (fun _ => ⟨hh.1.le, hh.2⟩) (0, d)
  change β * Real.exp (-β) * Torus.floor N β ^ 2 ≤
    (Torus.frame G L).T (fun _ => h) 0 (0 + project L (Infrared.step d)) at hu
  rw [zero_add, Torus.homogeneous_T, sub_zero] at hu
  exact hu

theorem step_lower (hN : 3 ≤ N.val) (hij : i ≠ j) (hb : 0 < b)
    (hβ : β ∈ Set.Icc b B) (hh : h ∈ Set.Ioc (0 : ℝ) 1) (d : Fin 3) :
    minimum N b B ≤ fieldKernel β i j h (Infrared.step d) := by
  have h0 := hb.trans_le hβ.1
  exact (minimum_le N hb hβ).trans (ge_of_tendsto'
    (Kernel.tendsto_torus (by omega) h0 hh.1 (Infrared.step d))
    (fun L => torus_lower hN hij h0 hh L d))

theorem lower (hN : 3 ≤ N.val) (hij : i ≠ j) (hb : 0 < b)
    (hβ : β ∈ Set.Icc b B) (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    minimum N b B ≤ Moment.radial (fieldKernel β i j h) := by
  have H := Kernel.bound hN hij (hb.trans_le hβ.1) hh.1
  have ht := (H.moment 2).le_tsum (Infrared.step 0) (fun x _ =>
    mul_nonneg (sq_nonneg _) (H.nonneg x))
  rw [rad_step, Nat.cast_one, one_pow, one_mul] at ht
  exact (step_lower hN hij hb hβ hh 0).trans ht

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width
end
