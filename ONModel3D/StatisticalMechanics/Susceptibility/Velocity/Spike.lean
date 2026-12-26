module

public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Box
public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Support

/-! The unit velocity at the origin detects every displacement except zero.
For small values of h² r³ X_r this controls the whole box sum by the mass
of the positive-field kernel plus a constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

open Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (mem_box_iff)
open QuantumFieldTheory.SpinField.NonGaussian (betaChi)
open QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
open Moment (X mass)
open scoped Topology

def spike {V : Type} [Zero V] [DecidableEq V] (x : V) : ℝ := if x = 0 then 1 else 0

theorem tendsto_spike (x : Site) :
    Tendsto (fun L : Side => spike (project L x)) atTop (𝓝 (spike x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Kernel.eventually_lift_project x] with L hL
  by_cases hx : x = 0
  · simp [hx, spike]
  have hp : project L x ≠ 0 := fun he => hx (hL.symm.trans (by rw [he, Kernel.lift_zero]))
  simp [spike, hx, hp]

theorem spike_upper (h : ℝ) (L : Side) :
    pair Finset.univ (periodic h L) (gap spike) ≤ 2 * ∑ z, periodic h L z := by
  have hu := support_le ({0} : Finset (Cube L)) (f := spike) (W := fun _ => 1)
    (periodic_nonneg h L) (fun x hx => by simpa [spike] using hx)
    (fun x y => by unfold spike; split_ifs <;> norm_num)
  simpa using hu

theorem spike_lower (r : ℕ) :
    X r / 2 - 1 / 2 ≤ pair (box r) G (gap spike) := by
  have h₀ : (0 : Site) ∈ box r := mem_box_iff.mpr (by simp)
  have hp (x y : Site) : 0 ≤ G (y-x) * gap spike x y := mul_nonneg (G_nonneg _) (sq_nonneg _)
  calc
    _ = ∑ z ∈ (box r).erase 0, G z := by rw [Finset.sum_erase_eq_sub h₀, G_sum, G_zero]
    _ = ∑ z ∈ (box r).erase 0, G (z-0) * gap spike 0 z := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp [gap, spike, (Finset.mem_erase.mp hz).1]
    _ ≤ ∑ z ∈ box r, G (z-0) * gap spike 0 z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => hp _ _)
    _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ z ∈ box r, G (z-x) * gap spike x z)
      (fun x _ => Finset.sum_nonneg fun z _ => hp x z) h₀

theorem mass_nonneg {h : ℝ} (hh : 0 < h) : 0 ≤ mass h :=
  tsum_nonneg (Kernel.nonneg (by decide) (by decide) betaChi_pos hh)

theorem small {C h : ℝ} {r : ℕ}
    (hC : 0 < C) (hRay : Ray.Estimate C) (hh : 0 < h) (hr : 1 ≤ r)
    (hs : h^2 * (r : ℝ)^3 * X r ≤ 1) :
    X r ≤ (1 + 4*C*(1+factor)) * (1 + mass h) := by
  have hS : box r ⊆ box (3*r) := fun _ hx =>
    mem_box_iff.mpr ((mem_box_iff.mp hx).trans (by omega))
  have ht : Tendsto (fun L : Side => 2 * ∑ z, periodic h L z) atTop (𝓝 (2 * mass h)) :=
    (Kernel.tendsto_sum (N := 2) (i := 0) (j := 1) (by decide) (by decide) betaChi_pos hh).const_mul 2
  have hm := mass_nonneg hh
  have hu := compare hC hRay hh hr hS (F := fun _ => spike) (f := spike)
    (fun x _ => tendsto_spike x) ht (spike_upper h) (by positivity)
  have he : X r / 2 - 1 / 2 ≤ C * (1 + factor) * (2 * mass h) :=
    ((spike_lower r).trans hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_of_le_one_right factor_pos.le hs)) hC.le) (by positivity))
  have hF := factor_pos
  linarith only [he, hm, show 0 ≤ C * (1+factor) by positivity]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
end
