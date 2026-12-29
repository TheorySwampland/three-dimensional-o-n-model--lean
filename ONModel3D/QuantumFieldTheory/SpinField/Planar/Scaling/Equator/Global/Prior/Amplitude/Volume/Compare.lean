module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Cell
public import UniqueCFT.Entropy.StatePin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The digit state is near the compressed angle state

Fix the measured digits and any angles with these digits. On each cell
of the two ends all densities are constant up to a small factor, so the
amplitude of the digits is near the cell average of the wave function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics UniqueCFT.Entropy
open Plane (layer word data sample block)
open Amplitude.Schmidt (compress)

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {ε : ℝ} {m x y x₀ y₀ : Config}

theorem measure_split {E F : Set Config} (he : MeasurableSet E) (hf : MeasurableSet F)
    (C : Finset Site) (h₁ : ∀ σ τ : Config, (∀ x ∈ C, σ x = τ x) → (σ ∈ E ↔ τ ∈ E))
    (h₂ : ∀ σ τ : Config, (∀ x ∉ C, σ x = τ x) → (σ ∈ F ↔ τ ∈ F)) :
    haar.real (E ∩ F) = haar.real E * haar.real F := by
  have hp : (fun p : Config × Config => blend C p.1 p.2) ⁻¹' (E ∩ F) = E ×ˢ F := by
    ext p
    exact and_congr (h₁ _ _ fun x hx => blend_of_mem hx) (h₂ _ _ fun x hx => blend_of_notMem hx)
  rw [measureReal_def,← (blend_preserving C).measure_preimage (he.inter hf).nullMeasurableSet,hp,
    Measure.prod_prod,ENNReal.toReal_mul]
  rfl

theorem continuous_parameter_on (μ : Measure Config) [IsFiniteMeasure μ] {f : Config × Config → ℝ}
    (hf : Continuous f) : Continuous fun x => ∫ y, f (x,y) ∂μ := by
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact continuous_of_dominated (bound := fun _ => M)
    (fun x => (hf.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    (fun x => .of_forall fun τ => hm _ trivial) (integrable_const M)
    (.of_forall fun τ => hf.comp (Continuous.prodMk_left τ))

/-- Haar volume of one cell. -/
def volume (k : ℕ) (A : Finset Sweep.Site) (i : UniqueCFT.Entropy.Pattern (block k A)) : ℝ :=
  haar.real (cell k A ⁻¹' {i})

theorem volume_nonneg (i : UniqueCFT.Entropy.Pattern (block k A)) : 0 ≤ volume k A i :=
  measureReal_nonneg

theorem measurable_slot (k : ℕ) (A : Finset Sweep.Site)
    (i : UniqueCFT.Entropy.Pattern (block k A)) : MeasurableSet (cell k A ⁻¹' {i}) :=
  measurable_cell k A (measurableSet_singleton i)

theorem slot_congr {i : UniqueCFT.Entropy.Pattern (block k A)} {σ τ : Config}
    (h : ∀ x ∈ flat A, σ x = τ x) : σ ∈ cell k A ⁻¹' {i} ↔ τ ∈ cell k A ⁻¹' {i} := by
  change cell k A σ = i ↔ cell k A τ = i
  rw [cell_depends h]

theorem continuous_pair_right (A B : Finset Sweep.Site) (m : Config) :
    Continuous fun p : Config × Config => pair A B m p.1 p.2 :=
  (continuous_pair A B).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

section Record

variable (c : Cut n Z A B T)

include c

theorem pair_left (m x y : Config) : ∀ i ∈ flat A, pair A B m x y i = x i := by
  intro i hi
  rw [pair,blend_of_notMem (Finset.disjoint_left.mp (flat_disjoint c.apart) hi),blend_of_mem hi]

omit c in
theorem pair_right (m x y : Config) : ∀ i ∈ flat B, pair A B m x y i = y i :=
  fun _ hi => blend_of_mem hi

theorem volume_joint (p : UniqueCFT.Entropy.Pattern (block k Z))
    (i : UniqueCFT.Entropy.Pattern (block k A)) (j : UniqueCFT.Entropy.Pattern (block k B)) :
    haar.real (cell k Z ⁻¹' {p} ∩ (cell k A ⁻¹' {i} ∩ cell k B ⁻¹' {j})) =
      volume k Z p * (volume k A i * volume k B j) := by
  rw [measure_split (measurable_slot ..) ((measurable_slot ..).inter (measurable_slot ..)) (flat Z)
    (fun _ _ => slot_congr) fun σ τ h => and_congr
      (slot_congr fun x hx => h x (Finset.disjoint_right.mp (flat_disjoint c.left) hx))
      (slot_congr fun x hx => h x (Finset.disjoint_right.mp (flat_disjoint c.right) hx)),
    measure_split (measurable_slot ..) (measurable_slot ..) (flat A) (fun _ _ => slot_congr)
      fun σ τ h => slot_congr fun x hx =>
        h x (Finset.disjoint_right.mp (flat_disjoint c.apart) hx)]
  rfl

/-- Cells of the three parts control the glued configurations on the plane. -/
theorem joint_close {σ : Config} (h₁ : cell k Z σ = cell k Z m) (h₂ : cell k A σ = cell k A x)
    (h₃ : cell k B σ = cell k B y) :
    Close (width k) (flat (layer n)) σ (pair A B m x y) := by
  intro i hi
  rw [cover_flat c] at hi
  rcases Finset.mem_union.mp hi with hi|hi
  · rcases Finset.mem_union.mp hi with hi|hi
    · rw [pair_record c m x y i hi]
      exact cell_close h₁ i hi
    rw [pair_left c m x y i hi]
    exact cell_close h₂ i hi
  rw [pair_right m x y i hi]
  exact cell_close h₃ i hi

/-- Middle value of the two amplitudes. -/
def middle (n k : ℕ) (Z A B : Finset Sweep.Site) (m x y : Config) : ℝ :=
  √(volume k A (cell k A x) * volume k B (cell k B y) *
    ((cube n).dens (flat (layer n)) (pair A B m x y) / (cube n).dens (flat Z) m))

theorem digit_near (hp : UniqueCFT.Entropy.weight (data (sample n)) (cell k Z m) ≠ 0)
    (x y : Config) :
    Near (2 * (rate n * width k)) (amplitude (PinnedLaw (data (sample n)) (cell k Z m))
      (block k A) (block k B) (cell k A x) (cell k B y)) (middle n k Z A B m x y) := by
  let e := rate n * width k
  have he : 0 ≤ e := mul_nonneg (rate_nonneg n) (width_nonneg k)
  let D := (cube n).dens
  have hd (S : Finset Site) (σ : Config) : 0 < D S σ := (cube n).dens_pos S σ
  let E := cell k Z ⁻¹' {cell k Z m} ∩ (cell k A ⁻¹' {cell k A x} ∩ cell k B ⁻¹' {cell k B y})
  have hE : MeasurableSet E := (measurable_slot ..).inter ((measurable_slot ..).inter
    (measurable_slot ..))
  have hs : flat (layer n) ⊆ box n := fun _ hx => (mem_layer.mp hx).1
  have hz : flat Z ⊆ flat (layer n) := (cover_flat c) ▸ (by grind)
  have ha : flat A ⊆ flat (layer n) := (cover_flat c) ▸ (by grind)
  have hb : flat B ⊆ flat (layer n) := (cover_flat c) ▸ (by grind)
  have h₁ : (data (sample n)).toMeasure.real (cylinder (cell k Z m) ∩
      (cylinder (cell k A x) ∩ cylinder (cell k B y))) = ∫ σ in E, D (flat (layer n)) σ ∂haar :=
    data_real hs ((measurableSet_cylinder _).inter ((measurableSet_cylinder _).inter
      (measurableSet_cylinder _))) fun σ τ h => and_congr
        (slot_congr (i := cell k Z m) fun x hx => h x (hz hx)) (and_congr
          (slot_congr (i := cell k A x) fun x hx => h x (ha hx))
          (slot_congr (i := cell k B y) fun x hx => h x (hb hx)))
  have h₂ : UniqueCFT.Entropy.weight (data (sample n)) (cell k Z m) =
      ∫ σ in cell k Z ⁻¹' {cell k Z m}, D (flat Z) σ ∂haar :=
    data_real (hz.trans hs) (measurableSet_cylinder _) fun σ τ h =>
      slot_congr (i := cell k Z m) h
  have n₁ : Near e (∫ σ in E, D (flat (layer n)) σ ∂haar)
      (haar.real E * D (flat (layer n)) (pair A B m x y)) :=
    Near.integral hE (integrable ((cube n).continuous_dens _) haar).integrableOn fun σ hσ =>
      dens_close (width_nonneg k) (joint_close c hσ.1 hσ.2.1 hσ.2.2)
  have n₂ : Near e (∫ σ in cell k Z ⁻¹' {cell k Z m}, D (flat Z) σ ∂haar)
      (volume k Z (cell k Z m) * D (flat Z) m) :=
    Near.integral (measurable_slot ..) (integrable ((cube n).continuous_dens _) haar).integrableOn
      fun σ hσ => dens_close (width_nonneg k) (cell_close hσ)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
