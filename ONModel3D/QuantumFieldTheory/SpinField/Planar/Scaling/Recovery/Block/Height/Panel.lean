module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Layout

/-! Use one height per concentric shell at each covering center.
A spin in several coverings receives the sum of their precisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian Scaling.Equator.Window
open Ramp (Panel)
open Ramp.Shell (InBand Middle Motion)
open Stress.Fixed.Construction.Mesh.Height.Minimum (volume_cube mem_cube)
open Stress.Fixed.Construction.Mesh.Root.Block
open scoped ENNReal Classical

variable {m n r : ℕ} {L : ℝ} {T : Finset Site}

/-- The heights for all centers are fixed simultaneously. -/
abbrev Heights (T : Finset Site) (n : ℕ) := ↥T → Fin n → ℝ

def cap (m n : ℕ) : ℝ := 1 + (m : ℝ) * n

theorem cap_ge (m n : ℕ) : 1 ≤ cap m n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

def slope (c : Site) (r : ℕ) (L : ℝ) (z : Site) (i : Fin n) :=
  if InBand c r (Band.start i) (Band.stop i) z then L else 0

/-- Cut arbitrary real parameters down to the unit interval. This keeps
the one-center estimate valid for every setting of the other centers. -/
def level (t : ℝ) := min 1 (max 0 t)

theorem level_mem (t : ℝ) : level t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

theorem level_eq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : level t = t := by
  rw [level, max_eq_right ht.1, min_eq_right ht.2]

def weight (r : ℕ) (L : ℝ) (p : Heights T n) (z : Site) :=
  ∑ c : ↥T, ∑ i, level (p c i) * slope c.val r L z i

def panel (r : ℕ) (L : ℝ) (p : Heights T n) : Ramp.Panel :=
  ⟨Screen.region T (2*r),weight r L p⟩

theorem measurable_weight (r n : ℕ) (L : ℝ) (z : Site) :
    Measurable fun p : Heights T n => weight r L p z := by
  refine Finset.measurable_fun_sum _ fun c _ => Finset.measurable_fun_sum _ fun i _ => ?_
  have hm : Measurable fun p : Heights T n => p c i :=
    (measurable_pi_apply i).comp (measurable_pi_apply c)
  exact (measurable_const.min (measurable_const.max hm)).mul_const _

theorem slope_mem (hL : 0 ≤ L) (c : Site) (r : ℕ) (z : Site) (i : Fin n) :
    slope c r L z i ∈ Set.Icc 0 L := by
  unfold slope
  split
  · exact ⟨hL,le_rfl⟩
  exact ⟨le_rfl,hL⟩

theorem weight_mem (hc : T.card ≤ m) (hL : 0 ≤ L) (r : ℕ) (p : Heights T n) (z : Site) :
    weight r L p z ∈ Set.Icc 0 (cap m n * L) := by
  have hu (c : ↥T) (i : Fin n) : level (p c i) * slope c.val r L z i ≤ L :=
    (mul_le_of_le_one_left (slope_mem hL _ _ _ _).1 (level_mem _).2).trans
      (slope_mem hL _ _ _ _).2
  constructor
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (level_mem _).1 (slope_mem hL _ _ _ _).1
  refine (sum_le_sum fun c _ => sum_le_sum fun i _ => hu c i).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (Nat.cast_nonneg n)).trans (le_add_of_nonneg_left zero_le_one)) hL

theorem fits (hc : T.card ≤ m) (hL : 0 ≤ L) (r : ℕ) (p : Heights T n) :
    (panel r L p).Fits (Screen.region T (2*r)) (cap m n * L) :=
  ⟨Finset.Subset.refl _, fun _ _ => weight_mem hc hL _ _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height
end
