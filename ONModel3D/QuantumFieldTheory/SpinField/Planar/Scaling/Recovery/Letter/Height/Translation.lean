module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Shift

/-! An auxiliary vector of common shell displacements can be
integrated out before the independently chosen cell coordinates.
The enlarged box covers every translate of the original height law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open scoped ENNReal

open Mesh.Height.Minimum (cube mem_cube measurable_cube volume_cube)
open Block.Band (main mid unit start stop margin)
open Block (center width)
open Classical

variable {I : Type} [Fintype I]
    {n L : ℕ} {c v : Site} {C : Near × I → Finset Site} {tag : Near × I → Bool}
    {m δ : ℝ}

theorem translate_le {ι : Type} [Fintype ι] {g : (ι → ℝ) → ℝ≥0∞}
    (hg : Measurable g) (u : ι → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) δ) :
    (∫⁻ a in cube ι, g a) ≤ ∫⁻ a in base ι δ, g (a + u) := by
  have h := (measurePreserving_add_right volume u).restrict_preimage (measurable_cube ι)
  refine (h.lintegral_comp hg).symm.trans_le (lintegral_mono_set ?_)
  intro a ha i _
  have hi : a i + u i ∈ Set.Icc (0:ℝ) 1 := mem_cube.mp ha i
  exact ⟨by linarith [hi.1,(hu i).2], by linarith [hi.2,(hu i).1]⟩

theorem Test.integrate (h : Test n c L v C tag) (hd : 0 ≤ δ)
    (hv : volume (base (Near × I) δ) ≤ 2) {g : (Near × I → ℝ) → ℝ≥0∞}
    (hg : Measurable g) {B : ℝ≥0∞}
    (hb : ∀ a ∈ base (Near × I) δ,
      (∫⁻ q in cube (Fin (n+n)), g (a + shift c L v C tag δ q)) ≤ B) :
    (∫⁻ a in cube (Near × I), g a) ≤ B * 2 := by
  let S := base (Near × I) δ
  let D := cube (Fin (n+n))
  let u := shift (n := n) c L v C tag δ
  have hm : Measurable u := measurable_shift _ _ _ _ _ _
  have hj : Measurable (fun p : (Fin (n+n) → ℝ) × (Near × I → ℝ) =>
      g (p.2 + u p.1)) := hg.comp (measurable_snd.add (hm.comp measurable_fst))
  calc
    _ = ∫⁻ _ in D, (∫⁻ a in cube (Near × I), g a) := by
        rw [setLIntegral_const, volume_cube, mul_one]
    _ ≤ ∫⁻ q in D, ∫⁻ a in S, g (a + u q) :=
        setLIntegral_mono' (measurable_cube _) fun q hq =>
          translate_le hg (u q) (h.shift_mem hd hq)
    _ = ∫⁻ a in S, ∫⁻ q in D, g (a + u q) :=
        lintegral_lintegral_swap hj.aemeasurable
    _ ≤ ∫⁻ _ in S, B := setLIntegral_mono' (measurable_base _ _) hb
    _ ≤ B * 2 := by
        rw [setLIntegral_const]
        exact mul_le_mul_of_nonneg_left hv bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
