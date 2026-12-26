module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Shell

/-! Fix the octave before taking the volume limit. The even multiples of
its period are cofinal, and the shell is a fixed coordinate test on lifts. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open Filter
open PhaseDiagram.Threshold (Side project)
open Stiffness.Slab (fieldKernel torusKernel)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h : ℝ} {a : ℕ}

theorem frequently_period (ha : 0 < a) (n : ℕ) :
    ∃ᶠ L : Side in atTop, 2 * n ≤ L.val ∧ 64 * a ∣ L.val := by
  have hp : ∃ᶠ L : Side in atTop, 64 * a ∣ L.val := by
    refine frequently_atTop.mpr fun M => ?_
    have hd : M.val ≤ 64 * a * M.val := Nat.le_mul_of_pos_left _ (by positivity)
    have he : Even (64 * a * M.val) := ((by decide : Even 64).mul_right _).mul_right _
    exact ⟨⟨_, he, M.property.2.trans hd⟩, hd, dvd_mul_right _ _⟩
  exact (hp.and_eventually (Kernel.tendsto_side.eventually_ge_atTop (2*n))).mono fun _ h => h.symm

theorem tendsto_shell (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) (a : ℕ) :
    Tendsto (fun L : Side => Response.shell a (torusKernel i j β h (project L))) atTop
      (𝓝 (∑' x : Site, if 8 * a ≤ (x 0).natAbs ∧ (x 0).natAbs < 16 * a
        then fieldKernel β i j h x else 0)) :=
  Kernel.tendsto_subset hN hij hβ hh fun x => 8 * a ≤ (x 0).natAbs ∧ (x 0).natAbs < 16 * a

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
