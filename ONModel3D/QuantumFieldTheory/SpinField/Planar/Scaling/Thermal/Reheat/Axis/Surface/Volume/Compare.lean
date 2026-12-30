module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Compare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the finite record with the wave at the cell center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (layer word data block)
open Equator.Prior.Amplitude.Schmidt (compress)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (cell width width_nonneg cell_close volume measurable_slot slot_congr
  volume_joint joint_close Config haar integrable pair mem_layer cover_flat Near)

variable (β : ℝ)
variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {ε : ℝ} {m x y x₀ y₀ : Config}

section Record

variable (c : Cut n Z A B T)

include c

/-- Middle value of the two amplitudes. -/
def middle (n k : ℕ) (Z A B : Finset Sweep.Site) (m x y : Config) : ℝ :=
  √(volume k A (cell k A x) * volume k B (cell k B y) *
    ((cube β n).dens (flat (layer n)) (pair A B m x y) / (cube β n).dens (flat Z) m))

theorem digit_near (hp : UniqueCFT.Entropy.weight (data (sample β n)) (cell k Z m) ≠ 0)
    (x y : Config) :
    Near (2 * (rate β n * width k)) (amplitude (PinnedLaw (data (sample β n)) (cell k Z m))
      (block k A) (block k B) (cell k A x) (cell k B y)) (middle β n k Z A B m x y) := by
  let e := rate β n * width k
  have he : 0 ≤ e := mul_nonneg (rate_nonneg β n) (width_nonneg k)
  let D := (cube β n).dens
  have hd (S : Finset Site) (σ : Config) : 0 < D S σ := (cube β n).dens_pos S σ
  let E := cell k Z ⁻¹' {cell k Z m} ∩ (cell k A ⁻¹' {cell k A x} ∩ cell k B ⁻¹' {cell k B y})
  have hE : MeasurableSet E := (measurable_slot ..).inter ((measurable_slot ..).inter
    (measurable_slot ..))
  have hs : flat (layer n) ⊆ box n := fun _ hx => (mem_layer.mp hx).1
  have hz : flat Z ⊆ flat (layer n) := (cover_flat c) ▸ (by grind)
  have ha : flat A ⊆ flat (layer n) := (cover_flat c) ▸ (by grind)
  have hb : flat B ⊆ flat (layer n) := (cover_flat c) ▸ (by grind)
  have h₁ : (data (sample β n)).toMeasure.real (cylinder (cell k Z m) ∩
      (cylinder (cell k A x) ∩ cylinder (cell k B y))) = ∫ σ in E, D (flat (layer n)) σ ∂haar :=
    data_real β hs ((measurableSet_cylinder _).inter ((measurableSet_cylinder _).inter
      (measurableSet_cylinder _))) fun σ τ h => and_congr
        (slot_congr (i := cell k Z m) fun x hx => h x (hz hx)) (and_congr
          (slot_congr (i := cell k A x) fun x hx => h x (ha hx))
          (slot_congr (i := cell k B y) fun x hx => h x (hb hx)))
  have h₂ : UniqueCFT.Entropy.weight (data (sample β n)) (cell k Z m) =
      ∫ σ in cell k Z ⁻¹' {cell k Z m}, D (flat Z) σ ∂haar :=
    data_real β (hz.trans hs) (measurableSet_cylinder _) fun σ τ h =>
      slot_congr (i := cell k Z m) h
  have n₁ : Near e (∫ σ in E, D (flat (layer n)) σ ∂haar)
      (haar.real E * D (flat (layer n)) (pair A B m x y)) :=
    Near.integral hE (integrable ((cube β n).continuous_dens _) haar).integrableOn fun σ hσ =>
      dens_close β (width_nonneg k) (joint_close c hσ.1 hσ.2.1 hσ.2.2)
  have n₂ : Near e (∫ σ in cell k Z ⁻¹' {cell k Z m}, D (flat Z) σ ∂haar)
      (volume k Z (cell k Z m) * D (flat Z) m) :=
    Near.integral (measurable_slot ..) (integrable ((cube β n).continuous_dens _) haar).integrableOn
      fun σ hσ => dens_close β (width_nonneg k) (cell_close hσ)
  have hv : volume k Z (cell k Z m) ≠ 0 := by
    intro h
    rw [h₂] at hp
    have h₃ := n₂.1
    rw [h,zero_mul,mul_zero] at h₃
    exact hp (le_antisymm h₃ (integral_nonneg fun σ => (hd _ σ).le))
  have n₃ := n₁.div n₂ (integral_nonneg fun σ => (hd _ σ).le)
    (mul_nonneg measureReal_nonneg (hd _ _).le) (integral_nonneg fun σ => (hd _ σ).le)
    (mul_nonneg measureReal_nonneg (hd _ _).le)
  rw [← h₁,← h₂,← pinned_apply _ _ hp,volume_joint c,mul_assoc,mul_div_mul_left _ _ hv,
    mul_div_assoc] at n₃
  have n₄ := n₃.sqrt (add_nonneg he he)
  rw [← two_mul] at n₄
  exact n₄

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end
