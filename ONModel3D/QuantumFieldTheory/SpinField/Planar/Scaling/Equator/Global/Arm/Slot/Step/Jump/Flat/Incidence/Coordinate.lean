module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Profile
import Mathlib.Tactic.Linarith

/-! Measure both arms in increasing vertical coordinates. A seam
omitted from the chamber changes no nonzero angular slot almost
surely, and the root itself is taken away from that seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b T H m A : ℝ} {f : ℝ → ℝ}

def down (v : ℝ) (f : ℝ → ℝ) (y : ℝ) := -f (v-y)

theorem down_measurable (v : ℝ) (hf : Measurable f) :
    Measurable (down v f) :=
  (hf.comp (measurable_const.sub measurable_id')).neg

variable {u v : ℝ} {K : Set ℂ}

theorem read_down (S : Finset Sweep.Site → ℝ) (u v : ℝ) (f : ℝ → ℝ)
    (ha : ∀ z : ℂ, z.im ≠ 0 → (z ∈ K ↔ z.im ∈ Ioo u v ∧ f z.im < z.re))
    (y : ℝ) (hy : y ≠ 0) :
    inside S K (Complex.mk (f y) y) =
      rootCost S (front (v-u) (down v f)) (Complex.mk (-down v f (v-y)) (-(v-y))) := by
  let x := Complex.mk (f y) y
  let d := Complex.mk 0 v
  let E := front (v-u) (down v f)
  have hh (z : ℂ) (hz : z.im ≠ 0) : z-d ∈ E ↔ z ∈ K := by
    rw [ha z hz]
    change (-(z.im-v) ∈ Ioo 0 (v-u) ∧ - -f (v - -(z.im-v)) < z.re - 0) ↔ _
    rw [neg_neg,sub_zero,show v - -(z.im-v) = z.im by ring]
    refine and_congr ?_ Iff.rfl
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  have he : Complex.mk (-down v f (v-y)) (-(v-y)) = x-d := by
    apply Complex.ext <;> simp [down,x,d]
  rw [he]
  apply integral_congr_ae
  filter_upwards [ae_avoid_line x 0 1 0 (.inr one_ne_zero)] with a ha'
  apply congrArg (lower S)
  ext i
  have hn : (x + rotation a (embed i)).im ≠ 0 := by
    by_cases hi : i = 0
    · simpa [hi,x,rotation_apply] using hy
    simpa only [zero_mul,one_mul,zero_add] using ha' i hi
  change x + rotation a (embed i) ∈ K ↔ x-d + rotation a (embed i) ∈ E
  rw [sub_add_eq_add_sub,hh _ hn]

theorem rate (hs : StripEntropy S b) (hu : u < v)
    (hf : Profile (v-u) (down v f))
    (ha : ∀ z : ℂ, z.im ≠ 0 → (z ∈ K ↔ z.im ∈ Ioo u v ∧ f z.im < z.re)) :
    (∫ y in Ioo u v, inside S K (Complex.mk (f y) y)) = stripRate S (v-u) := by
  let q : ℝ → ℝ := fun y =>
    rootCost S (front (v-u) (down v f)) (Complex.mk (-down v f y) (-y))
  have ht := intervalIntegral.integral_comp_sub_left (a := u) (b := v) q v
  rw [sub_self,intervalIntegral.integral_of_le hu.le,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hu.le)] at ht
  have he := hf.total hs (sub_pos.mpr hu)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc] at he ⊢
  refine (integral_congr_ae ?_).trans (ht.trans he)
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with y hy
  exact read_down S u v f ha y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
