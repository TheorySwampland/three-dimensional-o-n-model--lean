module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Double
import Mathlib.Tactic

/-! A single lattice cube indexes the near part of both periodic sums.
The complementary representatives have macroscopic separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

open FixedCenter.Large (prismMap)
open Stiffness.Slab (lift map_lift)
open Displacement (separation)

variable {M : ℕ} [NeZero M] {w : ℕ+} {x : Site}

def region (w : ℕ+) (M : ℕ) [NeZero M] :=
  (Finset.univ : Finset (Shape.Box w M)).image lift

def center (L : ℕ+) := QFTModel.ONModel3D.box ((L.val-1)/2)

theorem center_mem : x ∈ center L ↔ Near L x := by
  rw [center, PhaseDiagram.Pressure.box_mem_iff]
  have hl := L.pos
  exact forall_congr' fun i => by omega

theorem center_subset (M : ℕ) [NeZero M] (hw : L.val ≤ w.val) :
    center L ⊆ region w M := by
  intro x hx
  exact Finset.mem_image.mpr ⟨prismMap (M * w.val) w.val x, Finset.mem_univ _,
    ((center_mem.mp hx).mono hw).project M⟩

theorem region_card (M : ℕ) [NeZero M] (hw : w.val ≤ 2 * L.val) :
    ((region w M).card : ℝ) ≤ (M:ℝ) * (2 * L.val : ℝ)^3 := by
  refine (Nat.cast_le.mpr (Finset.card_image_le (f := lift)
    (s := (Finset.univ : Finset (Shape.Box w M))))).trans ?_
  have h : (w.val:ℝ) ≤ 2 * L.val := by exact_mod_cast hw
  rw [Finset.card_univ, Shape.card_period]
  gcongr

theorem region_coord (hw : w.val ≤ 2 * L.val) (hx : x ∈ region w M) (i : Fin 3) :
    |(x i : ℝ)| ≤ (M:ℝ) * (2 * L.val : ℝ) := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
  have ha := Nat.mul_le_mul_left M hw
  have hb := (Nat.le_mul_of_pos_left _ (NeZero.pos M)).trans ha
  have hu {n : ℕ} [NeZero n] (u : ZMod n) : u.valMinAbs.natAbs ≤ n := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans (ZMod.val_lt u).le
  have ht : (lift z i).natAbs ≤ M * (2 * L.val) := by
    fin_cases i
    · exact (hu z.1).trans ha
    · exact (hu z.2.1).trans hb
    · exact (hu z.2.2).trans hb
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast ht

theorem outside {z : Shape.Box w M} (hz : lift z ∉ center L) :
    (1:ℝ)/2 * L.val ≤ (separation (L := side M w) (b := w) (d := w) z : ℝ) := by
  have he (i : Fin 3) :
      (lift z i).natAbs ≤ separation (L := side M w) (b := w) (d := w) z := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  rw [center_mem, Near] at hz
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  have ht := hi.trans (Nat.mul_le_mul_left _ (he i))
  rw [one_div, inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
