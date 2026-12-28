module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free
import Mathlib.Tactic.Abel

/-! Ginibre comparison on one lattice step. The two orientations give
the double insertions at the two ends, even with a repeated remote
label. All constants are uniform on the temperature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open StatisticalMechanics.PhaseDiagram NonGaussian Bridge Dipole
open Collision (State)
open Return (Active)
open XY (evaluation)

variable {ν : State} {β : ℝ} {u v x y : Site}

local macro "collect_bond" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul, ofMul_div]
             abel))

theorem ginibre (hν : Active ν) (x y u v : Site) :
    2 * fourPoint ν x y u v * twoPoint ν (u-v) ≤
      fourPoint ν x y v v + fourPoint ν x y u u := by
  let p := evaluation x * evaluation y / (evaluation u * evaluation v)
  let q := evaluation u / evaluation v
  have h := hν.corr_ginibre p q
  have hu : p*q = evaluation x * evaluation y / (evaluation v * evaluation v) := by
    unfold p q
    collect_bond
  have hv : p/q = evaluation x * evaluation y / (evaluation u * evaluation u) := by
    unfold p q
    collect_bond
  rw [hu,hv,show corr ν q = _ from hν.corr_dipole u v] at h
  exact h

def bond := Critical.Drop.axial (XY.freeState (betaChi / 2)) 1

theorem bond_pos : 0 < bond := free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _

theorem bond_le (hb : β ∈ Set.Icc (betaChi/2) betaChi) (w : Site) (i : Fin 3) :
    bond ≤ twoPoint (XY.freeState β) (w - (w + Pi.single i 1)) := by
  have hν := Active.of_mem (in_band hb)
  rw [sub_add_cancel_left, hν.twoPoint_neg,
    show (1:ℤ) = ((1:ℕ):ℤ) from rfl, hν.axial_eq i 1]
  exact StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono
    (half_pos NonGaussian.Threshold.betaChi_pos).le hb.1 _

/-- A short step carries at most the same cost as the double
insertion, up to a fixed nearest-neighbor factor. -/
theorem step (hb : β ∈ Set.Icc (betaChi/2) betaChi) (i : Fin 3) {D : ℝ}
    (hu : fourPoint (XY.freeState β) x y u u ≤ D)
    (hv : fourPoint (XY.freeState β) x y (u + Pi.single i 1) (u + Pi.single i 1) ≤ D) :
    fourPoint (XY.freeState β) x y u (u + Pi.single i 1) ≤ D / bond := by
  have hν := Active.of_mem (in_band hb)
  have hn := fourPoint_nonneg (in_band hb).1.le x y u (u + Pi.single i 1)
  have h := (mul_le_mul_of_nonneg_left (bond_le hb u i)
    (mul_nonneg zero_le_two hn)).trans (ginibre hν x y u _)
  rw [le_div_iff₀ bond_pos]
  linarith only [hu,hv,h]

theorem relative_le (hb : β ∈ Set.Icc (betaChi/2) betaChi) (i : ℕ) : relative β i ≤ 2 := by
  let ν := XY.freeState β
  let x : Site := Pi.single 0 ((2^i:ℕ):ℤ)
  have hν := Active.of_mem (in_band hb)
  have hx : 0 < g β i := free_axial_pos (in_band hb).1 _
  have h := Return.Label.point_upper hν x x 0 0
  rw [zero_sub, hν.twoPoint_neg] at h
  have he : fourPoint ν x x 0 0 = Charge.kernel ν x := by
    rw [← sub_zero x, ← hν.integral_kernel]
    simp only [sub_zero, fourPoint, sq, div_mul_div_comm]
    rfl
  rw [he] at h
  rw [relative, div_le_iff₀ hx, Qualification.amplitude, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  change Charge.kernel ν x ≤ (2 * twoPoint ν x)^2
  linarith only [h, sq_nonneg (twoPoint ν x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
