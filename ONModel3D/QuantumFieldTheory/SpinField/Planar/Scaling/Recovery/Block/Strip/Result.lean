module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! Conditional information in an inner or outer layer is at most
a constant times the ratio of its thickness to the separation scale,
in the critical free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block

open MeasureTheory Filter NonGaussian Finset
open Stress.Fixed.Construction.Displacement.Report.Layer (rect cmi)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem increment_free (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Increment ν M C :=
  increment (Scaling.Equator.Window.Ramp.Shell.nine_free hν) M

namespace Strip

theorem layer_difference (ν : ProbabilityMeasure (SpinConfiguration 2)) {U V : Finset Site}
    (B : Finset Site) (h : U ⊆ V) :
    cmi ν U V B = cmi ν ∅ B V - cmi ν ∅ B U := by
  rw [cmi,cmi,cmi,union_eq_right.mpr h,empty_union,empty_union,empty_union,
    union_comm U B,union_comm V B]
  ring

theorem reciprocal {C : ℝ} (hC : 0 < C) {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    C / ((n/k:ℕ):ℝ) ≤ (2*C) * k / n := by
  have hp : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hn)
  have hh : n ≤ 2*k*(n/k) := by
    have he := Nat.mod_add_div n k
    have hg := Nat.mod_lt n hk
    have hu := Nat.le_mul_of_pos_right k hp
    rw [mul_assoc,two_mul]
    omega
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr (hk.trans hn))]
  have hb : (n:ℝ) ≤ 2*k*((n/k:ℕ):ℝ) := by exact_mod_cast hh
  exact (mul_le_mul_of_nonneg_left hb hC.le).trans_eq (by ring)

end Strip


theorem layer_increment (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ e : Site × Site, Size e n M → ∀ B : Finset Site,
      (Disjoint B (rect (inflate e (12*n))) →
        cmi ν (rect e) (rect (inflate e k)) B ≤ C*k/n) ∧
      (B ⊆ rect (erode e (12*n)) → ∀ Ω : Finset Site, rect (inflate e (12*n)) ⊆ Ω →
        cmi ν (Ω \ rect (inflate e k)) (Ω \ rect e) B ≤ C*k/n) := by
  obtain ⟨C,hC,h⟩ := increment_free hν M
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h] with n hn k hk hn' e he B
  have hp : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hn')
  have hh := hn _ k hp hk (Nat.div_mul_le_self n k) e he B
  have hu : rect e ⊆ rect (inflate e k) := by
    intro x hx
    refine mem_rect.mpr fun i => ?_
    have hs := mem_rect.mp hx i
    simp only [inflate]
    omega
  constructor
  · intro hb
    rw [Strip.layer_difference _ B hu]
    exact (sub_le_iff_le_add'.mpr (hh.1 hb)).trans (Strip.reciprocal hC hk hn')
  intro hb Ω hΩ
  rw [Strip.layer_difference _ B (sdiff_subset_sdiff (Subset.refl Ω) hu)]
  exact (sub_le_iff_le_add'.mpr (hh.2 hb Ω hΩ)).trans (Strip.reciprocal hC hk hn')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block
