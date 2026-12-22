module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Addition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Moment

/-! Separate the active coefficient from its unused chains. Its loss is bounded by the full time moment tested against the unused mass deficit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

variable {E : Type} [Fintype E] {g : Graph I E} {w : I → ℝ}
variable {W : J → I → ℝ} {V : I → ℝ}

def partE (g : Graph I E) (w : I → ℝ) (W : J → I → ℝ) (S : Finset J) (j k : ℕ) :=
  active (mix g w w) (coeff W) j S (iterate (mix g w w) k (Z g)) 1 / Z g 1

def part (g : Graph I E) (w : I → ℝ) (W : J → I → ℝ) (S : Finset J) (j k : ℕ) :=
  (partE g w W S j k).toReal

theorem part_le (g : Graph I E) (hw : 0 ≤ w) (hv : variance g w 1 = 1)
    (W : J → I → ℝ) (S : Finset J) (j k : ℕ) :
    partE g w W S j k ≤ partE g w W S j 0 :=
  ENNReal.div_le_div_right (active_mono _ _ _ _ zero_le_one
    (fun _ hr hu => iterate_le (measurable_Z g) (unit_cap g hw hv) k hr hu)) _

theorem part_bound (g : Graph I E) (hw : 0 ≤ w) (hW : 0 ≤ W) (S : Finset J) (j : ℕ) :
    partE g w W S j 0 ≤ ENNReal.ofReal (moment g w j W S) := by
  rw [moment_eq g hw j hW]
  exact ENNReal.div_le_div_right (active_le _ _ _ _ (measurable_Z g) _) _

theorem part_top (g : Graph I E) (hw : 0 ≤ w) (hv : variance g w 1 = 1)
    (hW : 0 ≤ W) (S : Finset J) (j k : ℕ) : partE g w W S j k ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((part_le g hw hv W S j k).trans (part_bound g hw hW _ _))

theorem part_gap (g : Graph I E) (hw : 0 ≤ w) (hv : variance g w 1 = 1)
    (hW : 0 ≤ W) (S : Finset J) (j k : ℕ) :
    |part g w W S j 0 - part g w W S j k| ≤
      ∫ r, total W S 1 r * (1-family g w k r) ∂ensemble g w j := by
  let b := mix g w w
  let H (r : I → ℝ) := Z g r * ENNReal.ofReal (1-family g w k r)
  have hp : Continuous (fun r => 1-family g w k r) := continuous_const.sub (continuous_family ..)
  have hm : Measurable H := (measurable_Z g).mul hp.measurable.ennreal_ofReal
  have hh (r : I → ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
      Z g r ≤ iterate b k (Z g) r + H r := by
    rw [show b = mix g w w from rfl,iterate_eq g hw k hr hu,obs,show H r = Z g r * ENNReal.ofReal (1-family g w k r) from rfl,← mul_add,
      ← ENNReal.ofReal_add (family_nonneg g hw k r) (sub_nonneg.mpr (unit_family g hw hv k hr hu)),
      add_sub_cancel,ENNReal.ofReal_one,mul_one]
  have he := ENNReal.div_le_div_right
    (active_gap b (coeff W) j S (measurable_iterate _ (measurable_Z g) k) hm
      zero_le_one hh) (Z g 1)
  rw [ENNReal.add_div] at he
  have hl := cost_eq g hw j hW S hp
    (fun r hr hu => sub_nonneg.mpr (unit_family g hw hv k hr hu))
  change partE g w W S j 0 ≤ partE g w W S j k + counted b (coeff W) j S H 1 / Z g 1 at he
  rw [show counted b (coeff W) j S H 1 / Z g 1 = _ from hl.symm] at he
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨part_top g hw hv hW S j k,ENNReal.ofReal_ne_top⟩) he
  rw [ENNReal.toReal_add (part_top g hw hv hW _ _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg g w j (fun r hr hu =>
      mul_nonneg (total_nonneg hW S hu) (sub_nonneg.mpr (unit_family g hw hv k hr hu))))] at ht
  have hle := ENNReal.toReal_mono (part_top g hw hv hW _ _ _) (part_le g hw hv W S j k)
  rw [part,part,abs_of_nonneg (sub_nonneg.mpr hle)]
  exact sub_le_iff_le_add'.mpr ht

theorem moment_choose (g : Graph I E) (hw : 0 ≤ w) (hv : variance g w 1 = 1)
    (hW : 0 ≤ W) (S : Finset J) (k : ℕ) :
    moment g w k W S = ∑ j ∈ Finset.range (S.card+1),
      (k.choose j:ℝ) * part g w W S j (k-j) := by
  have he : ENNReal.ofReal (moment g w k W S) =
      ∑ j ∈ Finset.range (S.card+1), (k.choose j:ℝ≥0∞)*partE g w W S j (k-j) := by
    rw [moment_eq g hw k hW,truncate _ _ _ _ (measurable_Z g),div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [partE,div_eq_mul_inv,mul_assoc]
  rw [← ENNReal.toReal_ofReal (moment_nonneg g w k hW S),he,
    ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (part_top g hw hv hW _ _ _))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,part]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
