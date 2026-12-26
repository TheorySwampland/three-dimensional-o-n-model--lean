module

public import ONModel3D.StatisticalMechanics.Susceptibility.Sector.Coordinate
public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Pin

/-! A nonvanishing monomial on the singleton section gives a lower bound
exponential in the absolute tilt, of any prescribed integer degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Sector

open MeasureTheory
open LeeYang (prior)
open FixedCenter (poleSpin poleSpin_apply)
open FixedCenter.Large.Charge
open Stiffness.Slab (Plate fieldPotential)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} (hij : i ≠ j) {β : ℝ}

theorem size_pos {B : Type} [Fintype B] (x : B) (n : ℕ) :
    0 < size (plane hij) (x,i) n := by
  let f := (plane hij).generator (x,i)
  let s : B → Spin N := fun _ => poleSpin i
  have he : (f s).re = 1 := by
    change ((plane hij).coordinate i (poleSpin i).val).re = _
    rw [(plane hij).coordinate_neg (by simp [plane])]
    simp [poleSpin_apply]
  have hp : f s ≠ 0 := fun h => by simp [h] at he
  have hc : Continuous fun u => ‖f u ^ n‖^2 := (f.continuous.pow n).norm.pow 2
  have : (prior B N).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure fun _ : B => sphereLaw N
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := prior B N) (.of_compactSpace _)
    (fun _ => sq_nonneg _) (x := s) (pow_ne_zero _ (norm_ne_zero_iff.mpr (pow_ne_zero _ hp)))

/-- A single-site periodic section has two self-interactions, both nonnegative. -/
theorem singleton_nonneg (hβ : 0 ≤ β) (i : Fin N) (s : Plate 1 → Spin N) :
    0 ≤ fieldPotential β i 0 1 s := by
  change 0 ≤ sectionPotential _ _ _ s + 0 * _
  rw [zero_mul, add_zero, sectionPotential, bondPotential_apply]
  refine mul_nonneg hβ (Finset.sum_nonneg fun e _ => ?_)
  have he : sectionTarget 1 e = e.1 := Subsingleton.elim _ _
  rw [he, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Keeping just one word of length n, at the favored sign of the turn. -/
theorem singleton_lower (hβ : 0 ≤ β) (t : ℝ) (n : ℕ) :
    ((n.factorial : ℝ))⁻¹ * ((β / 2 * Real.exp |t|)^n *
      size (plane hij) ((0 : Plate 1),i) n) ≤
      level β (fun _ : Plate 1 => (plane hij).turn) (fun _ => t) (fieldPotential β i 0 1) := by
  let T := fun _ : Plate 1 => (plane hij).turn
  have h1 : level β T (fun _ => |t|) 0 ≤
      level β T (fun _ => |t|) (fieldPotential β i 0 1) := by
    have h := level_potential_le (β := β) T (fun _ => |t|) (V := 0)
      (W := fieldPotential β i 0 1) (c := 0)
      (fun s => by simpa using singleton_nonneg hβ i s)
    simpa using h
  have h2 : level β T (fun _ => |t|) (fieldPotential β i 0 1) =
      level β T (fun _ => t) (fieldPotential β i 0 1) := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact level_neg _ _ (fun _ => t) _
  have hw : β * (plane hij).weight |t| i = β / 2 * Real.exp |t| := by
    simp [Pairing.weight, plane]
    ring
  rw [← hw]
  exact (level_lower (plane hij) hβ |t| ((0 : Plate 1),i) n).trans (h1.trans_eq h2)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Sector
end
