module

public import ONModel3D.StatisticalMechanics.Cylinder.Compression.Bound

/-! The stabilizer average commutes with each stabilizer element.
Thus the same integral can be read with the smoothing factor placed
after the whole group element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression

open Filter MeasureTheory
open Restriction (H)
open Smoothing (average)
open Rotor (orbital)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

open Character (haar)

theorem commute (hR : IsType R) (n : ℕ) (g : H N) :
    R g.val * average (Smoothing.kernel N n) R = average (Smoothing.kernel N n) R * R g.val := by
  let κ := Smoothing.kernel N n
  have hk := Smoothing.continuous_kernel N n
  have hm := Character.conjugation (H N) g
  let f (x : Carrier d) (h : H N) := (κ h : ℂ) • R h.val x
  have hf (x) : Integrable (f x) (haar (H N)) :=
    ((Complex.continuous_ofReal.comp hk).smul ((hR.2.1 x).comp continuous_subtypeVal)).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply LinearMap.ext
  intro x
  change Rotor.act R g.val (average κ R x) = average κ R (R g.val x)
  rw [Smoothing.average_apply hk hR, Smoothing.average_apply hk hR,
    ← (Rotor.act R g.val).integral_comp_comm (hf x)]
  have he := integral_map hm.measurable.aemeasurable (f := f (R g.val x))
    (by rw [hm.map_eq]; exact (hf _).aestronglyMeasurable)
  rw [hm.map_eq] at he
  refine Eq.trans ?_ he.symm
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  change Rotor.act R g.val ((κ h : ℂ) • R h.val x) =
    (κ (g * h * g⁻¹) : ℂ) • R (g * h * g⁻¹).val (R g.val x)
  rw [show κ (g * h * g⁻¹) = κ h by
    unfold κ
    rw [Smoothing.kernel_comm n (g*h) g⁻¹, inv_mul_cancel_left]]
  rw [map_smul, Rotor.act_apply, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp,
    ← map_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul, inv_mul_cancel_right]

theorem rotated_integral (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ) (n : ℕ) (h : H N) :
    (∫ a, LinearMap.trace ℂ _ (R (Rotor.turn L a * h.val) * average (Smoothing.kernel N n) R)
      ∂Rotor.law N r ρ) =
      LinearMap.trace ℂ _ (orbital L r ρ R * average (Smoothing.kernel N n) R * R h.val) := by
  rw [← integral hR]
  simp only [map_mul, mul_assoc, commute hR n h]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression
end
