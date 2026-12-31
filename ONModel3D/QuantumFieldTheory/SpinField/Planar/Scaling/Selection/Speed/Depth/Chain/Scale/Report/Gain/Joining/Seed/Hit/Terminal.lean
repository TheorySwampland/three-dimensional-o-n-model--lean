module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Terminal
import Mathlib.Tactic.Positivity

/-! The terminal task reveals one true cell. A realization on a finite
word and the continuous spin configuration suffices for the estimate,
even when it does not encode the full private history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
open StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reflect.Trial (key samples)
local notation "Ω" => SpinConfiguration 2
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N t : ℕ} {i : Site} {T : Finset Site} {P : Sensor A 0 L}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}

open Shield.Raw (Evidence Probe Draw Weight)
open Shield.Layer (terminal terminal_read terminal_wall angles)
variable {Λ H R S : Finset Site} {W Y : Type} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] {w : Weight Λ W} {f : W → Y}
    {g : Word A N × Ω → Draw Λ W} {Z : Word A N × Ω → ℝ} {θ B : ℝ}

local notation "V" => terminal w f H R S
local notation "A₀" => Evidence.join (Probe.wall V) (angles W S)

local instance wordDiscrete : DiscreteMeasurableSpace (Word A N) :=
  ⟨fun s => s.to_countable.measurableSet⟩

local instance pairBorel : StandardBorelSpace (Word A N × Ω) :=
  @StandardBorelSpace.prod (Word A N) _ Ω _ (inferInstanceAs (StandardBorelSpace (Word A N)))
    (inferInstanceAs (StandardBorelSpace Ω))

local instance tapeDiscrete : DiscreteMeasurableSpace W :=
  ⟨fun s => s.to_countable.measurableSet⟩

local instance : Nonempty Ω := ⟨Stress.Fixed.exterior 0⟩

variable [Nonempty A] [IsProbabilityMeasure w.law]

set_option maxHeartbeats 600000 in
theorem terminal_cost
    (hν : IsFreeBoundaryState betaChi ν) (hg : Measurable g)
    (he : (samples ν p P N).map ((A₀).reading.view ∘ g) = w.law.map (A₀).reading.view)
    (hkeep : ∀ (q : Word A N × Ω) (τ : Ω), (∀ j, index 0 L j ∉ T → τ j = q.2 j) →
      (V).wall.same (g q) (g (q.1,τ)))
    (hθ : 0 < θ) (hz : Check Z B)
    (hc : Cost g (V).known.reading.view (V).read (redraw P N T) Z) :
    (∫ y, (V).hit θ y ∂w.law) ≤ 8/θ * ∫ x, Z x ∂samples ν p P N := by
  have hi (E : Evidence W) (h : E.Adds (V).wall) : Keeps L T (E.reading.view ∘ g) :=
    fun q τ hτ => Evidence.view_eq.mpr (h.same (hkeep q τ hτ)).symm
  have hm (E : Evidence W) (h : E.Adds (V).wall) (y : Draw Λ W) :
      E.reading.view ((A₀).reading.view y) = E.reading.view y :=
    Evidence.view_eq.mpr (h.same (Evidence.same_join.mp ((A₀).kept y)).1).symm
  have hp (E : Evidence W) (y : Draw Λ W) :
      ∀ᵐ z ∂w.posterior E y, E.reading.view z = E.reading.view y :=
    (w.stay E y).mono fun _ hy => Evidence.view_eq.mpr hy.symm
  have h₁ : (V).known.Adds (V).wall := Evidence.left _ _
  have h₂ : (V).wall.Adds (V).wall := ⟨Finset.Subset.refl _,fun _ _ h => h⟩
  refine bound (P := w.posterior (V).known) (Q := w.posterior (V).wall)
    (D := (V).wall.reading.view) hg (A₀).reading.measurable he ?_
    (invariant hν p P N T) hθ hz hc ?_ (V).known.reading.measurable
    (hm _ h₁) (V).known.reading.repeat_eq (w.stationary _) (hp _)
    (fun y => w.same _ ((V).known.kept y).symm)
    (stays ((V).known.reading.measurable.comp hg) (hi _ h₁)) (V).wall.reading.measurable
    (hm _ h₂) (V).wall.reading.repeat_eq (w.stationary _) (hp _)
    (fun y => w.same _ ((V).wall.kept y).symm)
    (stays ((V).wall.reading.measurable.comp hg) (hi _ h₂))
  · intro y
    obtain ⟨h₃,h₄⟩ := Evidence.same_join.mp ((A₀).kept y).symm
    exact terminal_read.mpr ⟨h₁.same h₃,Shield.Layer.angles_same.mp h₄⟩
  · exact fun _ _ h => Evidence.view_eq.mpr (h₁.same (Evidence.view_eq.mp h))

set_option maxHeartbeats 600000 in
theorem uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A W Y : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
      {Λ H R S : Finset Site} {w : Weight Λ W} [IsProbabilityMeasure w.law] {f : W → Y}
      {L N t : ℕ} {P : Sensor A 0 L} {p : Reference.Letters A} {κ δ θ : ℝ}
      {i : Site} {T : Finset Site} {g : Word A N × Ω → Draw Λ W},
      let u := terminal w f H R S
      let a := (u.wall.join (angles W S)).reading.view
      Reported ν p P κ δ → δ ≤ δ₀ → 16 ≤ t → StatisticalMechanics.move i (box t) ⊆ box N →
      i ∈ T → T ⊆ box N → 0 < θ → Measurable g →
      (samples ν p P N).map (a ∘ g) = w.law.map a →
      (∀ q q', u.known.same (g q) (g q') → key L t T i q = key L t T i q') →
      (∀ (q : Word A N × Ω) (τ : Ω), (∀ j, index 0 L j ∉ T → τ j = q.2 j) →
        u.wall.same (g q) (g (q.1,τ))) →
      (∀ q q', u.known.same (g q) (g q') → (∀ j ∈ tile 0 L i, q.2 j = q'.2 j) →
        u.read.view (g q) = u.read.view (g q')) →
      (∫ y, u.hit θ y ∂w.law) ≤ 8/θ * (C*(1+(t:ℝ))^2*Real.exp (-(c*t))) := by
  obtain ⟨δ₀,C,c,hδ₀,hC,hc,hkey⟩ := Reflect.Trial.key_compare hν
  refine ⟨δ₀,C,c,hδ₀,hC,hc,?_⟩
  intro A W Y _ _ _ _ _ _ _ Λ H R S w _ f L N t P p κ δ θ i T g u a h hδ ht hN hi hT hθ hg he hk hd hv
  obtain ⟨Z,⟨B,hz⟩,_,hm,hb⟩ := hkey h hδ ht hN hi hT
  refine (terminal_cost (H := H) (R := R) (S := S) (w := w) (f := f)
    hν hg he hd hθ hz ?_).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  refine cost hi hg ?_ ?_ ?_ hb
  · exact fun q τ hτ => Evidence.view_eq.mpr (terminal_wall.mp (hd q τ hτ)).1.symm
  · exact fun q q' hh => hv q q' (Evidence.view_eq.mp hh)
  · exact fun q q' hh => hk q q' (Evidence.view_eq.mp hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit
end
