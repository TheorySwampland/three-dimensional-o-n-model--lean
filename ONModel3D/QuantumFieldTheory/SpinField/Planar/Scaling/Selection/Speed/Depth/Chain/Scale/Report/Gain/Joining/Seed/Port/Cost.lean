module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Project

/-! Average the scalar cost against the posterior preserving both
observations. This keeps the pointwise comparison after reduction
and leaves its original mean unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

variable {A W : Type} [Fintype A] [Fintype W] [MeasurableSpace A] [MeasurableSpace W]
    [MeasurableSingletonClass A] [MeasurableSingletonClass W]
    {Λ Γ T : Finset Site} {R L : ℕ} {w : Weight Λ W}
    {P : Sensor A 0 L} {D H : Evidence W} {E : Evidence (Word A R)}

variable {p : Project Λ W A R Γ} {μ : Measure (Word A R × Ω)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure w.law]

namespace Project

local notation "Check" => Stress.Fixed.Gap.Report.Test
variable {Y : Type} {a : Tape A R Γ → Y} {Z : Draw Λ W → ℝ} {c : ℝ}
    {F : Evidence (Word A R)}

def cost (p : Project Λ W A R Γ) (w : Weight Λ W) (D H : Evidence W)
    (Z : Draw Λ W → ℝ) (x : Tape A R Γ) := ∫ y, Z y ∂w.posterior (D.join H) (p.lift x)

omit [Fintype A] [MeasurableSingletonClass A] [IsProbabilityMeasure w.law] in
theorem test (p : Project Λ W A R Γ) (h : Check Z c) : Check (p.cost w D H Z) c :=
  ⟨(h.1.stronglyMeasurable.integral_kernel (κ := w.posterior (D.join H))).measurable.comp
     p.section_map,fun _ => h.mean _⟩

omit [Fintype A] [MeasurableSingletonClass A] [IsProbabilityMeasure μ] in
theorem mean (h : p.Match D E) (g : p.Match H F) (hz : Check Z c)
    (hw : μ.map (record Γ) = w.law.map p.view) :
    (∫ q, p.cost w D H Z (record Γ q) ∂μ) = ∫ x, Z x ∂w.law := by
  have hm := (test (w := w) (D := D) (H := H) p hz).1
  rw [← integral_map (record_measurable Γ).aemeasurable hm.aestronglyMeasurable,hw,
    integral_map p.measurable.aemeasurable hm.aestronglyMeasurable]
  have ht := Kernel.integral_comp (a := ()) (κ := Kernel.const Unit w.law)
    (η := w.posterior (D.join H)) (hz.integrable _)
  refine Eq.trans ?_ (show (∫ x, ∫ y, Z y ∂w.posterior (D.join H) x ∂w.law) = _ from by
    simpa only [Kernel.comp_const,Kernel.const_apply,w.stationary] using ht.symm)
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he : (D.join H).same (p.lift (p.view x)) x := Evidence.same_join.mpr
    ⟨(h ..).mpr (by rw [p.right]; exact E.self _),(g ..).mpr (by rw [p.right]; exact F.self _)⟩
  dsimp only [cost]
  rw [w.same _ he]

omit [Fintype A] [MeasurableSingletonClass A] [IsProbabilityMeasure w.law] in
theorem compare (hz : Check Z c)
    (hc : ∀ x, Compare (w.posterior D x) (w.posterior H x) (a ∘ p.view) (Z x / 2))
    (x : Tape A R Γ) :
    Compare (p.reduced w D x) (p.reduced w H x) a (p.cost w D H Z x / 2) := by
  intro f hf ha
  let u := p.lift x
  let ρ := w.posterior (D.join H) u
  have hb : Shield.Frontier.Bounded (f ∘ p.view) :=
    ⟨hf.measurable.comp p.measurable,fun _ => hf.lower _,fun _ => hf.upper _⟩
  have he := fun y => hc y _ hb (fun _ _ he => ha _ _ he)
  rw [reduced,reduced,Kernel.comap_apply,Kernel.comap_apply,Kernel.map_apply _ p.measurable,
    Kernel.map_apply _ p.measurable,integral_map p.measurable.aemeasurable
      hf.measurable.aestronglyMeasurable,integral_map p.measurable.aemeasurable
      hf.measurable.aestronglyMeasurable,cost,← integral_div]
  rw [← sub_le_iff_le_add']
  refine le_trans (le_of_eq (show (∫ y, f (p.view y) ∂w.posterior D u) -
      (∫ y, f (p.view y) ∂w.posterior H u) = ∫ _ : Draw Λ W, _ ∂ρ from by
        rw [integral_const,probReal_univ,one_smul])) ?_
  refine integral_mono_ae (integrable_const _) ((hz.integrable ρ).div_const _) ?_
  filter_upwards [w.stay (D.join H) u] with y hy
  obtain ⟨h₁,h₂⟩ := Evidence.same_join.mp hy
  simpa only [Function.comp_apply,← w.same _ h₁,← w.same _ h₂] using sub_le_iff_le_add'.mpr (he y)

end Project

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
