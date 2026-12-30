module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Compress
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the two compressed square roots in the thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (layer word data block)
open Equator.Prior.Amplitude.Schmidt (compress)
open Equator.Prior (Cut flat)
open Equator.Prior.Volume (cell cell_depends width width_nonneg cell_close Weight
  continuous_parameter_on volume volume_nonneg measurable_slot continuous_pair_right pair_left
  pair_right joint_close Config haar blend blend_of_mem blend_of_notMem integrable pair
  pair_record Near Close)

variable (β : ℝ)
variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {m x y x₀ y₀ : Config}

theorem slope_near (S R : Finset Site) (m : Config) {δ : ℝ} (hδ : 0 ≤ δ) (h : Close δ R x y) :
    Near (rate β n * δ) ((cube β n).slope S R m x) ((cube β n).slope S R m y) := by
  have hc : Close δ (S ∪ R) (blend R x m) (blend R y m) := by
    intro i _
    by_cases hr : i ∈ R
    · rw [blend_of_mem hr,blend_of_mem hr]
      exact h i hr
    rw [blend_of_notMem hr,blend_of_notMem hr,sub_self,norm_zero]
    exact hδ
  have hd := fun σ S => ((cube β n).dens_pos S σ).le
  have := (dens_close β hδ hc).div (Near.refl ((cube β n).dens S m)) (hd _ _) (hd _ _) (hd _ _) (hd _ _)
  rwa [add_zero] at this

section Record

variable (c : Cut n Z A B T)

include c

theorem wave_eq (m x y : Config) : wave β n Z A B (pair A B m x y) =
    √((cube β n).dens (flat (layer n)) (pair A B m x y) / (cube β n).dens (flat Z) m /
      ((cube β n).slope (flat Z) (flat A) m x * (cube β n).slope (flat Z) (flat B) m y)) := by
  rw [← slope_wave β c,← mul_assoc,mul_div_cancel_left₀ _
    (mul_pos ((cube β n).slope_pos ..) ((cube β n).slope_pos ..)).ne',
    Real.sqrt_sq (wave_pos β ..).le]

theorem wave_near (h₁ : cell k A x = cell k A x₀) (h₂ : cell k B y = cell k B y₀) :
    Near (3 * (rate β n * width k)) (wave β n Z A B (pair A B m x y))
      (wave β n Z A B (pair A B m x₀ y₀)) := by
  have he : 0 ≤ rate β n * width k := mul_nonneg (rate_nonneg β n) (width_nonneg k)
  have hd := fun σ S => ((cube β n).dens_pos S σ).le
  have hs := fun R σ => ((cube β n).slope_pos (flat Z) R m σ).le
  have hc : Close (width k) (flat (layer n)) (pair A B m x y) (pair A B m x₀ y₀) := by
    refine joint_close c (cell_depends (pair_record c m x y)) ?_ ?_
    · exact (cell_depends (pair_left c m x y)).trans h₁
    exact (cell_depends (pair_right m x y)).trans h₂
  have n₁ := (dens_close β (width_nonneg k) hc).div (Near.refl ((cube β n).dens (flat Z) m))
    (hd _ _) (hd _ _) (hd _ _) (hd _ _)
  have n₂ := (slope_near β (n := n) (flat Z) (flat A) m (width_nonneg k) (cell_close h₁)).mul
    (slope_near β (n := n) (flat Z) (flat B) m (width_nonneg k) (cell_close h₂))
    (hs _ _) (hs _ _) (hs _ _) (hs _ _)
  have n₃ := (n₁.div n₂ (div_nonneg (hd _ _) (hd _ _)) (div_nonneg (hd _ _) (hd _ _))
    (mul_nonneg (hs _ _) (hs _ _)) (mul_nonneg (hs _ _) (hs _ _))).sqrt (by linarith)
  rw [wave_eq β c,wave_eq β c]
  have hq : rate β n * width k + 0 + (rate β n * width k + rate β n * width k) =
      3 * (rate β n * width k) := by ring
  rwa [hq] at n₃

theorem compress_near (m x₀ y₀ : Config) :
    Near (7 * (rate β n * width k)) (compress ((cube β n).law (flat Z) (flat A) m)
      ((cube β n).law (flat Z) (flat B) m) (cell k A) (cell k B)
        (fun x y => wave β n Z A B (pair A B m x y)) (cell k A x₀) (cell k B y₀))
      (middle β n k Z A B m x₀ y₀) := by
  let e := rate β n * width k
  have he : 0 ≤ e := mul_nonneg (rate_nonneg β n) (width_nonneg k)
  let sa := (cube β n).slope (flat Z) (flat A) m
  let sb := (cube β n).slope (flat Z) (flat B) m
  let ψ := fun x y => wave β n Z A B (pair A B m x y)
  let E := cell k A ⁻¹' {cell k A x₀}
  let F := cell k B ⁻¹' {cell k B y₀}
  have hE : MeasurableSet E := measurable_slot ..
  have hF : MeasurableSet F := measurable_slot ..
  have ca : Continuous sa := (cube β n).continuous_slope ..
  have cb : Continuous sb := (cube β n).continuous_slope ..
  have pa (x : Config) : 0 ≤ sa x := ((cube β n).slope_pos ..).le
  have pb (x : Config) : 0 ≤ sb x := ((cube β n).slope_pos ..).le
  have pw (x y : Config) : 0 ≤ ψ x y := (wave_pos β ..).le
  have cw : Continuous fun p : Config × Config => sb p.2 * ψ p.1 p.2 :=
    (cb.comp continuous_snd).mul ((continuous_wave β ..).comp (continuous_pair_right A B m))
  have hi (x : Config) (hx : x ∈ E) : Near (e + 3*e) (∫ y in F, sb y * ψ x y ∂haar)
      (volume k B (cell k B y₀) * (sb y₀ * ψ x₀ y₀)) :=
    Near.integral hF (integrable (cw.comp (Continuous.prodMk_right x)) haar).integrableOn
      fun y hy => (slope_near β _ _ m (width_nonneg k) (cell_close hy)).mul (wave_near β c hx hy)
        (pb _) (pb _) (pw _ _) (pw _ _)
  have h₁ : Near (e + (e + 3*e)) (∫ x in E, sa x * ∫ y in F, sb y * ψ x y ∂haar ∂haar)
      (volume k A (cell k A x₀) * (sa x₀ *
        (volume k B (cell k B y₀) * (sb y₀ * ψ x₀ y₀)))) :=
    Near.integral hE (integrable (ca.mul (continuous_parameter_on (haar.restrict F) cw))
      haar).integrableOn fun x hx =>
        (slope_near β _ _ m (width_nonneg k) (cell_close hx)).mul (hi x hx) (pa _) (pa _)
          (integral_nonneg fun y => mul_nonneg (pb y) (pw x y))
          (mul_nonneg (volume_nonneg _) (mul_nonneg (pb _) (pw _ _)))
  have h₂ : Near e (∫ x in E, sa x ∂haar) (volume k A (cell k A x₀) * sa x₀) :=
    Near.integral hE (integrable ca haar).integrableOn fun x hx =>
      slope_near β _ _ m (width_nonneg k) (cell_close hx)
  have h₃ : Near e (∫ y in F, sb y ∂haar) (volume k B (cell k B y₀) * sb y₀) :=
    Near.integral hF (integrable cb haar).integrableOn fun x hx =>
      slope_near β _ _ m (width_nonneg k) (cell_close hx)
  have q₁ : 0 ≤ ∫ x in E, sa x ∂haar := integral_nonneg pa
  have q₂ : 0 ≤ ∫ y in F, sb y ∂haar := integral_nonneg pb
  have q₃ := mul_nonneg (volume_nonneg (cell k A x₀)) (pa x₀)
  have q₄ := mul_nonneg (volume_nonneg (cell k B y₀)) (pb y₀)
  have h₄ := (h₂.mul h₃ q₁ q₃ q₂ q₄).sqrt (add_nonneg he he)
  have h₅ := h₁.div h₄ (integral_nonneg fun x => mul_nonneg (pa x)
      (integral_nonneg fun y => mul_nonneg (pb y) (pw x y)))
    (mul_nonneg (volume_nonneg _) (mul_nonneg (pa _)
      (mul_nonneg (volume_nonneg _) (mul_nonneg (pb _) (pw _ _)))))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let Q := volume k A (cell k A x₀) * sa x₀ * (volume k B (cell k B y₀) * sb y₀)
  have hq : 0 ≤ Q := mul_nonneg q₃ q₄
  have h₆ : volume k A (cell k A x₀) * (sa x₀ *
      (volume k B (cell k B y₀) * (sb y₀ * ψ x₀ y₀))) / √Q = middle β n k Z A B m x₀ y₀ := by
    have hw := slope_wave β c m x₀ y₀
    calc
      _ = Q / √Q * ψ x₀ y₀ := by unfold Q; ring
      _ = √Q * √(ψ x₀ y₀ ^ 2) := by rw [Real.div_sqrt,Real.sqrt_sq (pw _ _)]
      _ = √(volume k A (cell k A x₀) * volume k B (cell k B y₀) *
          (sa x₀ * (sb y₀ * ψ x₀ y₀ ^ 2))) := by
        rw [← Real.sqrt_mul hq]
        exact congrArg Real.sqrt (by unfold Q; ring)
      _ = _ := congrArg (fun r => √(volume k A (cell k A x₀) * volume k B (cell k B y₀) * r)) hw
  rw [h₆,show e + (e + 3*e) + (e + e) = 7 * e by ring] at h₅
  have h₇ : compress ((cube β n).law (flat Z) (flat A) m) ((cube β n).law (flat Z) (flat B) m)
      (cell k A) (cell k B) ψ (cell k A x₀) (cell k B y₀) =
      (∫ x in E, sa x * ∫ y in F, sb y * ψ x y ∂haar ∂haar) /
        √((∫ x in E, sa x ∂haar) * ∫ y in F, sb y ∂haar) := by
    change (∫ x in E, ∫ y in F, ψ x y ∂_ ∂_) / √(((cube β n).law _ _ m).real E *
      ((cube β n).law _ _ m).real F) = _
    rw [Weight.law_real _ _ _ _ hE,Weight.law_real _ _ _ _ hF,Weight.setIntegral_law _ _ _ _ _ hE]
    simp only [Weight.setIntegral_law _ _ _ _ _ hF]
    rfl
  exact h₇ ▸ h₅

omit c in
theorem data_null {E : Set (Equator.Plane.Bit → Bool)} (he : MeasurableSet E) (h : ∀ σ, word σ ∉ E) :
    (data (sample β n)).toMeasure.real E = 0 := by
  rw [data,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply Equator.Plane.measurable_word he,
    show word ⁻¹' E = ∅ from Set.eq_empty_of_forall_notMem h,measure_empty,ENNReal.toReal_zero]

/-- Entrywise comparison of the digit amplitude with the compression. -/
theorem state_near (hp : UniqueCFT.Entropy.weight (data (sample β n)) (cell k Z m) ≠ 0)
    (i : UniqueCFT.Entropy.Pattern (block k A)) (j : UniqueCFT.Entropy.Pattern (block k B)) :
    Near (9 * (rate β n * width k)) (amplitude (PinnedLaw (data (sample β n)) (cell k Z m))
      (block k A) (block k B) i j) (compress ((cube β n).law (flat Z) (flat A) m)
      ((cube β n).law (flat Z) (flat B) m) (cell k A) (cell k B)
        (fun x y => wave β n Z A B (pair A B m x y)) i j) := by
  by_cases h : (∃ x, cell k A x = i) ∧ ∃ y, cell k B y = j
  · obtain ⟨⟨x,rfl⟩,y,rfl⟩ := h
    have h := (digit_near β c hp x y).trans (compress_near β c m x y).symm
    rwa [show 2 * (rate β n * width k) + 7 * (rate β n * width k) = 9 * (rate β n * width k) by ring] at h
  have h₁ : amplitude (PinnedLaw (data (sample β n)) (cell k Z m)) (block k A) (block k B) i j = 0 := by
    change √((PinnedLaw _ _).toMeasure.real (cylinder i ∩ cylinder j)) = 0
    rw [pinned_apply _ _ hp,data_null β ((measurableSet_cylinder _).inter
      ((measurableSet_cylinder _).inter (measurableSet_cylinder _))) fun σ hσ =>
        h ⟨⟨σ,hσ.2.1⟩,σ,hσ.2.2⟩,zero_div,Real.sqrt_zero]
  have h₂ : compress ((cube β n).law (flat Z) (flat A) m) ((cube β n).law (flat Z) (flat B) m)
      (cell k A) (cell k B) (fun x y => wave β n Z A B (pair A B m x y)) i j = 0 := by
    change (∫ x in cell k A ⁻¹' {i}, ∫ y in cell k B ⁻¹' {j}, wave β n Z A B (pair A B m x y)
      ∂(cube β n).law (flat Z) (flat B) m ∂(cube β n).law (flat Z) (flat A) m) /
        √(((cube β n).law (flat Z) (flat A) m).real (cell k A ⁻¹' {i}) *
          ((cube β n).law (flat Z) (flat B) m).real (cell k B ⁻¹' {j})) = 0
    rw [not_and_or] at h
    rcases h with h|h
    · rw [show cell k A ⁻¹' {i} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩,
        setIntegral_empty,zero_div]
    rw [show cell k B ⁻¹' {j} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩]
    simp only [setIntegral_empty,integral_zero,zero_div]
  rw [h₁,h₂]
  exact ⟨by simp,by simp⟩

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end
