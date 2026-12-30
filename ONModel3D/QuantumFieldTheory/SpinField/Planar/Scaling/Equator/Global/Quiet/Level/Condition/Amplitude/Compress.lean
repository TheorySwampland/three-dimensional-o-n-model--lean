module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Resolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cell compression of a field wave agrees with the digit
amplitude up to an entrywise multiplicative error. Empty cells
contribute zero on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude

open Filter MeasureTheory UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Prior.Volume (Config Weight Near Close blend blend_of_mem blend_of_notMem
  haar integrable cell width width_nonneg volume volume_nonneg measurable_slot pair pair_record
  pair_left pair_right cell_depends joint_close cell_close continuous_pair_right continuous_parameter_on)
open Equator.Plane (word data block)
open Equator.Prior.Amplitude.Schmidt (compress)
open scoped Topology

variable {n : ℕ} (u : Mirror n) {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ}

variable {k : ℕ} {m x y x₀ y₀ : Config}

theorem slope_near (S R : Finset Site) (m : Config) {δ : ℝ} (hδ : 0 ≤ δ) (h : Close δ R x y) :
    Near (rate u * δ) (u.law.slope S R m x) (u.law.slope S R m y) := by
  have hc : Close δ (S ∪ R) (blend R x m) (blend R y m) := by
    intro i _
    by_cases hr : i ∈ R
    · rw [blend_of_mem hr,blend_of_mem hr]
      exact h i hr
    rw [blend_of_notMem hr,blend_of_notMem hr,sub_self,norm_zero]
    exact hδ
  have hd := fun σ S => (u.law.dens_pos S σ).le
  have := (dens_close u hδ hc).div (Near.refl (u.law.dens S m)) (hd _ _) (hd _ _) (hd _ _) (hd _ _)
  rwa [add_zero] at this

section Record

variable (c : Equator.Prior.Cut n Z A B T)

include c

theorem wave_eq (m x y : Config) : wave u Z A B (pair A B m x y) =
    √(u.law.dens (flat (layer n)) (pair A B m x y) / u.law.dens (flat Z) m /
      (u.law.slope (flat Z) (flat A) m x * u.law.slope (flat Z) (flat B) m y)) := by
  rw [← slope_wave u c,← mul_assoc,mul_div_cancel_left₀ _
    (mul_pos (u.law.slope_pos ..) (u.law.slope_pos ..)).ne',
    Real.sqrt_sq (wave_pos ..).le]

theorem wave_near (h₁ : cell k A x = cell k A x₀) (h₂ : cell k B y = cell k B y₀) :
    Near (3 * (rate u * width k)) (wave u Z A B (pair A B m x y))
      (wave u Z A B (pair A B m x₀ y₀)) := by
  have he : 0 ≤ rate u * width k := mul_nonneg (rate_nonneg u) (width_nonneg k)
  have hd := fun σ S => (u.law.dens_pos S σ).le
  have hs := fun R σ => (u.law.slope_pos (flat Z) R m σ).le
  have hc : Close (width k) (flat (layer n)) (pair A B m x y) (pair A B m x₀ y₀) := by
    refine joint_close c (cell_depends (pair_record c m x y)) ?_ ?_
    · exact (cell_depends (pair_left c m x y)).trans h₁
    exact (cell_depends (pair_right m x y)).trans h₂
  have n₁ := (dens_close u (width_nonneg k) hc).div (Near.refl (u.law.dens (flat Z) m))
    (hd _ _) (hd _ _) (hd _ _) (hd _ _)
  have n₂ := (slope_near u (flat Z) (flat A) m (width_nonneg k) (cell_close h₁)).mul
    (slope_near u (flat Z) (flat B) m (width_nonneg k) (cell_close h₂))
    (hs _ _) (hs _ _) (hs _ _) (hs _ _)
  have n₃ := (n₁.div n₂ (div_nonneg (hd _ _) (hd _ _)) (div_nonneg (hd _ _) (hd _ _))
    (mul_nonneg (hs _ _) (hs _ _)) (mul_nonneg (hs _ _) (hs _ _))).sqrt (by linarith)
  rw [wave_eq u c,wave_eq u c]
  have hq : rate u * width k + 0 + (rate u * width k + rate u * width k) =
      3 * (rate u * width k) := by ring
  rwa [hq] at n₃

theorem compress_near (m x₀ y₀ : Config) :
    Near (7 * (rate u * width k)) (compress (u.law.law (flat Z) (flat A) m)
      (u.law.law (flat Z) (flat B) m) (cell k A) (cell k B)
        (fun x y => wave u Z A B (pair A B m x y)) (cell k A x₀) (cell k B y₀))
      (middle u k Z A B m x₀ y₀) := by
  let e := rate u * width k
  have he : 0 ≤ e := mul_nonneg (rate_nonneg u) (width_nonneg k)
  let sa := u.law.slope (flat Z) (flat A) m
  let sb := u.law.slope (flat Z) (flat B) m
  let ψ := fun x y => wave u Z A B (pair A B m x y)
  let E := cell k A ⁻¹' {cell k A x₀}
  let F := cell k B ⁻¹' {cell k B y₀}
  have hE : MeasurableSet E := measurable_slot ..
  have hF : MeasurableSet F := measurable_slot ..
  have ca : Continuous sa := u.law.continuous_slope ..
  have cb : Continuous sb := u.law.continuous_slope ..
  have pa (x : Config) : 0 ≤ sa x := (u.law.slope_pos ..).le
  have pb (x : Config) : 0 ≤ sb x := (u.law.slope_pos ..).le
  have pw (x y : Config) : 0 ≤ ψ x y := (wave_pos ..).le
  have cw : Continuous fun p : Config × Config => sb p.2 * ψ p.1 p.2 :=
    (cb.comp continuous_snd).mul ((continuous_wave ..).comp (continuous_pair_right A B m))
  have hi (x : Config) (hx : x ∈ E) : Near (e + 3*e) (∫ y in F, sb y * ψ x y ∂haar)
      (volume k B (cell k B y₀) * (sb y₀ * ψ x₀ y₀)) :=
    Near.integral hF (integrable (cw.comp (Continuous.prodMk_right x)) haar).integrableOn
      fun y hy => (slope_near u _ _ m (width_nonneg k) (cell_close hy)).mul (wave_near u c hx hy)
        (pb _) (pb _) (pw _ _) (pw _ _)
  have h₁ : Near (e + (e + 3*e)) (∫ x in E, sa x * ∫ y in F, sb y * ψ x y ∂haar ∂haar)
      (volume k A (cell k A x₀) * (sa x₀ *
        (volume k B (cell k B y₀) * (sb y₀ * ψ x₀ y₀)))) :=
    Near.integral hE (integrable (ca.mul (continuous_parameter_on (haar.restrict F) cw))
      haar).integrableOn fun x hx =>
        (slope_near u _ _ m (width_nonneg k) (cell_close hx)).mul (hi x hx) (pa _) (pa _)
          (integral_nonneg fun y => mul_nonneg (pb y) (pw x y))
          (mul_nonneg (volume_nonneg _) (mul_nonneg (pb _) (pw _ _)))
  have h₂ : Near e (∫ x in E, sa x ∂haar) (volume k A (cell k A x₀) * sa x₀) :=
    Near.integral hE (integrable ca haar).integrableOn fun x hx =>
      slope_near u _ _ m (width_nonneg k) (cell_close hx)
  have h₃ : Near e (∫ y in F, sb y ∂haar) (volume k B (cell k B y₀) * sb y₀) :=
    Near.integral hF (integrable cb haar).integrableOn fun x hx =>
      slope_near u _ _ m (width_nonneg k) (cell_close hx)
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
      (volume k B (cell k B y₀) * (sb y₀ * ψ x₀ y₀))) / √Q = middle u k Z A B m x₀ y₀ := by
    have hw := slope_wave u c m x₀ y₀
    calc
      _ = Q / √Q * ψ x₀ y₀ := by unfold Q; ring
      _ = √Q * √(ψ x₀ y₀ ^ 2) := by rw [Real.div_sqrt,Real.sqrt_sq (pw _ _)]
      _ = √(volume k A (cell k A x₀) * volume k B (cell k B y₀) *
          (sa x₀ * (sb y₀ * ψ x₀ y₀ ^ 2))) := by
        rw [← Real.sqrt_mul hq]
        exact congrArg Real.sqrt (by unfold Q; ring)
      _ = _ := congrArg (fun r => √(volume k A (cell k A x₀) * volume k B (cell k B y₀) * r)) hw
  rw [h₆,show e + (e + 3*e) + (e + e) = 7 * e by ring] at h₅
  have h₇ : compress (u.law.law (flat Z) (flat A) m) (u.law.law (flat Z) (flat B) m)
      (cell k A) (cell k B) ψ (cell k A x₀) (cell k B y₀) =
      (∫ x in E, sa x * ∫ y in F, sb y * ψ x y ∂haar ∂haar) /
        √((∫ x in E, sa x ∂haar) * ∫ y in F, sb y ∂haar) := by
    change (∫ x in E, ∫ y in F, ψ x y ∂_ ∂_) / √((u.law.law _ _ m).real E *
      (u.law.law _ _ m).real F) = _
    rw [Weight.law_real _ _ _ _ hE,Weight.law_real _ _ _ _ hF,Weight.setIntegral_law _ _ _ _ _ hE]
    simp only [Weight.setIntegral_law _ _ _ _ _ hF]
    rfl
  exact h₇ ▸ h₅

omit c in
theorem data_null {E : Set (Plane.Bit → Bool)} (he : MeasurableSet E) (h : ∀ σ, word σ ∉ E) :
    (data (Turn.ensemble u.law)).toMeasure.real E = 0 := by
  rw [data,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply Plane.measurable_word he,
    show word ⁻¹' E = ∅ from Set.eq_empty_of_forall_notMem h,measure_empty,ENNReal.toReal_zero]

/-- Entrywise comparison of the digit amplitude with the compression. -/
theorem state_near (hp : UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) (cell k Z m) ≠ 0)
    (i : UniqueCFT.Entropy.Pattern (block k A)) (j : UniqueCFT.Entropy.Pattern (block k B)) :
    Near (9 * (rate u * width k)) (amplitude (PinnedLaw (data (Turn.ensemble u.law)) (cell k Z m))
      (block k A) (block k B) i j) (compress (u.law.law (flat Z) (flat A) m)
      (u.law.law (flat Z) (flat B) m) (cell k A) (cell k B)
        (fun x y => wave u Z A B (pair A B m x y)) i j) := by
  by_cases h : (∃ x, cell k A x = i) ∧ ∃ y, cell k B y = j
  · obtain ⟨⟨x,rfl⟩,y,rfl⟩ := h
    have h := (digit_near u c hp x y).trans (compress_near u c m x y).symm
    rwa [show 2 * (rate u * width k) + 7 * (rate u * width k) = 9 * (rate u * width k) by ring] at h
  have h₁ : amplitude (PinnedLaw (data (Turn.ensemble u.law)) (cell k Z m)) (block k A) (block k B) i j = 0 := by
    change √((PinnedLaw _ _).toMeasure.real (cylinder i ∩ cylinder j)) = 0
    rw [pinned_apply _ _ hp,data_null u ((measurableSet_cylinder _).inter
      ((measurableSet_cylinder _).inter (measurableSet_cylinder _))) fun σ hσ =>
        h ⟨⟨σ,hσ.2.1⟩,σ,hσ.2.2⟩,zero_div,Real.sqrt_zero]
  have h₂ : compress (u.law.law (flat Z) (flat A) m) (u.law.law (flat Z) (flat B) m)
      (cell k A) (cell k B) (fun x y => wave u Z A B (pair A B m x y)) i j = 0 := by
    change (∫ x in cell k A ⁻¹' {i}, ∫ y in cell k B ⁻¹' {j}, wave u Z A B (pair A B m x y)
      ∂u.law.law (flat Z) (flat B) m ∂u.law.law (flat Z) (flat A) m) /
        √((u.law.law (flat Z) (flat A) m).real (cell k A ⁻¹' {i}) *
          (u.law.law (flat Z) (flat B) m).real (cell k B ⁻¹' {j})) = 0
    rw [not_and_or] at h
    rcases h with h|h
    · rw [show cell k A ⁻¹' {i} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩,
        setIntegral_empty,zero_div]
    rw [show cell k B ⁻¹' {j} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩]
    simp only [setIntegral_empty,integral_zero,zero_div]
  rw [h₁,h₂]
  exact ⟨by simp,by simp⟩

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude
end
