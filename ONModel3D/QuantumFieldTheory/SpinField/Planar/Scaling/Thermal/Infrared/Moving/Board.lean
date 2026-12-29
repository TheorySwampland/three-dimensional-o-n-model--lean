module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Board.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Clipping
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Pickup

/-! The conditional wall has the same exterior pairings as its source. Both wall readings are observable in disjoint boxes on the scaled mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics
open Stress.Fixed.Construction.Trim (clip)

variable {L : ℕ → Infrared.Row} {b : ℕ → Length.Band} {a : ℕ → Spacing}
    {r u z : ℕ → ℝ} {G : ℝ → ℝ} {H : Dipole} {Δ p C M K : ℝ} {n : ℕ}

theorem Aligned.radius (h : Aligned L b a u) (j i : ℕ) :
    ⌊((scaledMesh (beat j) ∘ a) i).val⁻¹⌋₊ =
      (L i).radius (((2 : ℝ)^j)⁻¹ * u i) := by
  rw [Function.comp_apply, scaledMesh, inv_div, div_eq_mul_inv, h.mesh, mul_left_comm]
  rfl

theorem Aligned.read (h : Aligned L b a u) (G : ℝ → ℝ) (H : Dipole) (r z : ℕ → ℝ)
    (j i : ℕ) {Y : Observable}
    (hY : DependsOn Y ((Panel.inner (scaledMesh (beat j) ∘ a) i : Set Site)ᶜ)) :
    Infrared.pairing (L i).state (layer L G H r u z j 1 i) Y =
      Infrared.pairing (L i).state (source L G H r z i) Y := by
  rw [Panel.inner, h.radius] at hY
  rw [layer, one_mul, Mode.exterior (L i) G H (r i) (z i) le_rfl]
  · simp only [pairing, source, Mode.entry, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul]
  · intro σ η
    apply hY
    intro x hx
    exact dite_eq_right fun hm => hx (Cut.box_subset (Nat.sub_le _ _) hm)

theorem Aligned.walls (h : Aligned L b a u)
    (ht : Expansion.Trial L G H r u z Δ p C M K n) (j : ℕ) (T : ℝ) {δ : ℝ} (hd : 0 < δ) :
    let a' := scaledMesh (beat j) ∘ a
    ∃ R : ℕ → ℕ, ∀ᶠ i in atTop,
      DependsOn (clipped T (layer L G H r u z j 1 i)) (Panel.inner a' i : Set Site) ∧
      DependsOn (score (layer L G H r u z j 64 i) hd) (Panel.outer a' R i : Set Site) := by
  let x (i : ℕ) := ((2 : ℝ)^j)⁻¹ * u i
  refine ⟨fun i => (L i).radius (64*x i), ?_⟩
  filter_upwards [h.large.eventually_ge_atTop 3, Magnify.small_radius ht.large ht.inner ht.small j]
    with i hn hu
  have hx : 1 ≤ x i := hu.1.trans hu.2
  have hy : x i ≤ 64 * x i :=
    le_mul_of_one_le_left (zero_le_one.trans hx) (by norm_num)
  simp only [Panel.inner, Panel.outer, layer, one_mul]
  rw [h.radius]
  constructor
  · have hw := ((L i).prediction_depends G ht.inside hn hu.1 hu.2).mono
      (Finset.coe_subset.mpr (Finset.sdiff_subset :
        (L i).boundary (x i) ⊆ box ((L i).radius (x i))))
    exact fun _ _ he => congrArg (fun v => clip T (z i * v)) (hw he)
  · have hb : 64 * (L i).radius (x i) ≤ (L i).radius (64 * x i) := by
      simpa using Magnify.radius_mul (L i) 64 (zero_le_one.trans hx)
    have hl : 16 * (L i).radius (x i) ≤ (L i).radius (64 * x i) - 1 := by omega
    have hw := ((L i).prediction_depends G ht.inside hn hu.1 (hu.2.trans hy)).mono
      (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Cut.box_subset hl)))
    exact fun _ _ he => congrArg (fun v => z i * v / (|z i*v| + δ)) (hw he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
