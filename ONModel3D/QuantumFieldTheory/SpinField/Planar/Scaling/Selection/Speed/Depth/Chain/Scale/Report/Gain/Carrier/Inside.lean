module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast
import Mathlib.Tactic.Linarith

/-! The cost of comparing two conditional logarithms grows with the
size of the center alone, uniformly in the size of the two exteriors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory Reference
open Meet.Reading (project event positive)
open Meet.Taylor (loss)
open scoped Classical

variable {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ : ℝ} {V S : Finset Site}

def inside (p : Letters A) (V S : Finset Site) (x : ↥V → A) :=
  entries p V x / entries p (V \ S) (project sdiff_subset x)

theorem inside_bounds (hκ : 0 < κ) (hp : Lower p κ) (h : S ⊆ V) (x : ↥V → A) :
    κ ^ S.card ≤ inside p V S x ∧ inside p V S x ≤ 1 := by
  let W := V \ S
  let hW : W ⊆ V := sdiff_subset
  let y := project hW x
  let u := fun f : ↥(↑S : Set Site)ᶜ → A => fun i : ↥W =>
    f ⟨i.val,(mem_sdiff.mp i.property).2⟩
  let B := u ⁻¹' {y}
  have hB : MeasurableSet B := (measurableSet_singleton y).preimage
    (Measurable.of_eval fun i => measurable_pi_apply (⟨i.val,(mem_sdiff.mp i.property).2⟩ : ↥(↑S : Set Site)ᶜ))
  have hb : Reference.outside S B = event W y := rfl
  have he : event S (project h x) ∩ event W y = event V x := by
    ext f
    change (S.restrict f = project h x ∧ W.restrict f = y) ↔ V.restrict f = x
    constructor
    · rintro ⟨hs,hw⟩
      funext i
      by_cases hi : i.val ∈ S
      · exact congrFun hs ⟨i.val,hi⟩
      exact congrFun hw ⟨i.val,mem_sdiff.mpr ⟨i.property,hi⟩⟩
    · intro hx
      exact ⟨congrArg (project h) hx,congrArg (project hW) hx⟩
  have hs := hp S (project h x) B hB
  rw [hb,show cylinder (α := fun _ : Site => A) S {project h x} = event S (project h x) from rfl,he] at hs
  have hlo := ENNReal.toReal_mono (measure_ne_top _ _) hs
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hκ.le _)] at hlo
  have hWpos := positive hp hκ W y
  refine ⟨(le_div_iff₀ hWpos).mpr hlo,(div_le_one hWpos).mpr ?_⟩
  exact measureReal_mono (show event V x ⊆ event W y from he ▸ Set.inter_subset_right)

theorem log_inside (hκ : 0 < κ) (hp : Lower p κ) (h : S ⊆ V) (x : ↥V → A) :
    -(S.card * |Real.log κ|) ≤ Real.log (inside p V S x) ∧ Real.log (inside p V S x) ≤ 0 := by
  obtain ⟨hl,hu⟩ := inside_bounds hκ hp h x
  have hm := Real.log_le_log (pow_pos hκ _) hl
  rw [Real.log_pow] at hm
  refine ⟨le_trans ?_ hm,Real.log_nonpos ((pow_pos hκ _).le.trans hl) hu⟩
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_abs_le _) (Nat.cast_nonneg _)

theorem log_inside_sub (hκ : 0 < κ) (hp : Lower p κ) (h : S ⊆ V) (x : ↥V → A)
    {W : Finset Site} (h' : S ⊆ W) (y : ↥W → A) :
    |Real.log (inside p V S x) - Real.log (inside p W S y)| ≤ S.card * |Real.log κ| := by
  obtain ⟨h₁,h₂⟩ := log_inside hκ hp h x
  obtain ⟨h₃,h₄⟩ := log_inside hκ hp h' y
  exact abs_le.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
