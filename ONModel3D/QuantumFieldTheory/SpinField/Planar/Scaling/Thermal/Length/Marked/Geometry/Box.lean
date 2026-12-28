module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! A fixed near patch fits the marked bridge in one cube. Its
positions are independent of both remote labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry

open NonGaussian
open Collision.Fusion.Estimate.Patch
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)

theorem remote_gap {r R : ℕ} (h : 4*r ≤ R) {x z : Site}
    (hx : x ∈ remote R) (hz : z ∈ box (5*r/2)) :
    (R:ℝ) ≤ dist x z ∧ x-z ∈ box (10*R) := by
  obtain ⟨hx,hx₀⟩ := mem_remote.mp hx
  have hz' := (box_mem_iff _ _).mp hz
  refine ⟨gap (by have := hz' 0; omega), (box_mem_iff _ _).mpr fun k => ?_⟩
  have := (box_mem_iff _ _).mp hx k
  have := hz' k
  rw [Pi.sub_apply]
  omega

theorem inner (d : ℕ) (hd : 5 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i : ℕ, d ≤ i → ∃ U V Y : Finset Site,
      δ * (↑(2^i:ℕ):ℝ)^3 ≤ U.card ∧ δ * (↑(2^i:ℕ):ℝ)^3 ≤ V.card ∧
      δ * (↑(2^i:ℕ):ℝ)^3 ≤ Y.card ∧ U ⊆ box (5*2^i/2) ∧
      V ⊆ box (2^i/4) ∧ Y ⊆ box (2^i/4) ∧
      (∀ u ∈ U, ∀ v ∈ V, (↑(2^i:ℕ):ℝ) ≤ dist v u) ∧
      ∀ v ∈ V, ∀ y ∈ Y, v-y ∈ box (6 * 2^(i-d)) ∧ (↑(2^(i-d):ℕ):ℝ) ≤ dist v y := by
  let δ := 1 / ((2:ℝ)^d)^3
  refine ⟨δ,by positivity,fun i hi => ?_⟩
  let t : ℕ := 2^(i-d)
  have he : (2:ℕ)^i = 2^d * t := by unfold t; rw [← pow_add,Nat.add_sub_of_le hi]
  have ht : 32*t ≤ 2^i :=
    (Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd)).trans_eq he.symm
  have ht' : 16*t ≤ 2^i := by omega
  have hvol : δ * (↑(2^i:ℕ):ℝ)^3 ≤ (box t).card := by
    rw [box_card,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,mul_pow,← mul_assoc,
      show δ * ((2:ℝ)^d)^3 = 1 from div_mul_cancel₀ _ (by positivity),one_mul]
    exact_mod_cast Nat.pow_le_pow_left (by omega : t ≤ 2*t+1) 3
  have hs : (shifted (2^i) t).card = (box t).card :=
    Finset.card_image_of_injective _ (add_right_injective _)
  have hδ : (0:ℝ) * (↑(2^i:ℕ):ℝ) ≤ t := by rw [zero_mul]; exact Nat.cast_nonneg _
  refine ⟨shifted (2^i) t,box t,Charge.Cube.right t,by rwa [hs],hvol,
    by rwa [Charge.Cube.card_right],fun _ hu => (shifted_mem ht' hu).1,
    Critical.Cut.box_subset (by omega),Charge.Cube.subset_right (by omega),
    fun _ hu _ hv => (separation ht' hδ hu hv).2.1,?_⟩
  have h₀ : (0:Site) ∈ box t := by
    rw [Critical.mem_box_norm,norm_zero]
    exact Nat.cast_nonneg _
  have hu : (Pi.single 0 (2*((2^i:ℕ):ℤ)) : Site) + 0 ∈ shifted (2^i) t :=
    Finset.mem_image.mpr ⟨0,h₀,rfl⟩
  exact fun _ hv => (separation ht' hδ hu hv).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry
