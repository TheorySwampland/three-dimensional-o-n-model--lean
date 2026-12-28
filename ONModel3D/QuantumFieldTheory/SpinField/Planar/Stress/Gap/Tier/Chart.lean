module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition

/-! # Orthogonal coordinates on the mirror half space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

abbrev Screen := WithLp 2 (ℝ × Plane)

def pole : Screen := WithLp.toLp 2 (1, 0)

/-- An orthogonal chart sending the first coordinate to the chosen normal. -/
structure Chart (a : Space) where
  iso : Screen ≃ₗᵢ[ℝ] Space
  axis : iso pole = a

theorem pole_unit : ‖pole‖ = 1 := by
  have h : ‖pole‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [pole]
  nlinarith [norm_nonneg pole]

theorem chart_exists {a : Space} (ha : ‖a‖ = 1) : Nonempty (Chart a) := by
  have h : Module.finrank ℝ Screen = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
    simp [Module.finrank_prod, Plane]
  let i : Screen ≃ₗᵢ[ℝ] Space :=
    ((stdOrthonormalBasis ℝ Screen).reindex (finCongr h)).repr
  have hn : ‖i pole‖ = ‖a‖ := by rw [i.norm_map, ha, pole_unit]
  exact ⟨i.trans (Submodule.span ℝ {i pole - a})ᗮ.reflection, Submodule.reflection_sub hn⟩

theorem turn_formula {a : Space} (ha : ‖a‖ = 1) (x : Space) :
    turn a x = (⟪a, x⟫_ℝ • a + ⟪a, x⟫_ℝ • a) - x := by
  simp [turn, Submodule.reflection_singleton_apply, ha, two_smul]

namespace Chart

variable {a : Space} (c : Chart a)

def pt (t : ℝ) (z : Plane) : Space := c.iso (WithLp.toLp 2 (t, z))

@[simp] theorem pt_pole : c.pt 1 0 = a := c.axis

theorem norm_sq (t : ℝ) (z : Plane) : ‖c.pt t z‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
  rw [pt, c.iso.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp

include c in
theorem unit : ‖a‖ = 1 := by rw [← c.axis, c.iso.norm_map, pole_unit]

theorem inner_pt (t : ℝ) (z : Plane) : ⟪a, c.pt t z⟫_ℝ = t := by
  unfold pt
  conv_lhs => lhs; rw [← c.axis]
  rw [c.iso.inner_map_map]
  simp [pole, WithLp.prod_inner_apply]

theorem add (s t : ℝ) (y z : Plane) : c.pt s y + c.pt t z = c.pt (s+t) (y+z) := by
  rw [pt, pt, ← map_add, ← WithLp.toLp_add]
  rfl

theorem neg (t : ℝ) (z : Plane) : -c.pt t z = c.pt (-t) (-z) := by
  rw [pt, ← map_neg, ← WithLp.toLp_neg]
  rfl

theorem turn_pt (t : ℝ) (z : Plane) : turn a (c.pt t z) = c.pt t (-z) := by
  rw [turn_formula c.unit, c.inner_pt]
  have h : t • a = c.pt t 0 := by
    conv_lhs => rhs; rw [← c.axis]
    simp [pt, pole, ← map_smul, ← WithLp.toLp_smul]
  rw [h, sub_eq_add_neg, c.neg, c.add, c.add]
  simp

theorem ne {t : ℝ} (ht : t ≠ 0) (z : Plane) : c.pt t z ≠ 0 := by
  intro h
  exact ht (by rw [← c.inner_pt t z, h, inner_zero_right])

theorem cont : Continuous (Function.uncurry c.pt) := by
  change Continuous (fun z : ℝ × Plane => c.iso (WithLp.toLp 2 z))
  fun_prop

theorem measure : MeasurePreserving (Function.uncurry c.pt) :=
  c.iso.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Plane)

theorem embedding : MeasurableEmbedding (Function.uncurry c.pt) :=
  ((MeasurableEquiv.toLp 2 (ℝ × Plane)).trans c.iso.toMeasurableEquiv).measurableEmbedding

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
