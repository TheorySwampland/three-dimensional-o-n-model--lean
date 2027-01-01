module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Canonical

/-! Project a posterior on the complete private trial to the finite
translated tape. Only a measurable section and equality of the
observed records are needed. -/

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

structure Project (Λ : Finset Site) (W A : Type) [MeasurableSpace W] [MeasurableSpace A]
    (R : ℕ) (Γ : Finset Site) where
  view : Draw Λ W → Tape A R Γ
  lift : Tape A R Γ → Draw Λ W
  right : ∀ x, view (lift x) = x
  measurable : Measurable view
  section_map : Measurable lift

namespace Project

variable (p : Project Λ W A R Γ)

def Match (D : Evidence W) (E : Evidence (Word A R)) :=
  ∀ x y, D.same x y ↔ E.same (p.view x) (p.view y)

def reduced (w : Weight Λ W) (D : Evidence W) : Kernel (Tape A R Γ) (Tape A R Γ) :=
  ((w.posterior D).map p.view).comap p.lift p.section_map

instance markov : IsMarkovKernel (p.reduced w D) := by
  have := Kernel.IsMarkovKernel.map (w.posterior D) p.measurable
  unfold reduced
  infer_instance

variable {p}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem Match.same (h : p.Match D E) {x y : Tape A R Γ} (he : E.same x y) :
    p.reduced w D x = p.reduced w D y := by
  have hd : D.same (p.lift x) (p.lift y) := (h ..).mpr (by rwa [p.right,p.right])
  rw [reduced,Kernel.comap_apply,Kernel.comap_apply,Kernel.map_apply _ p.measurable,
    Kernel.map_apply _ p.measurable,w.same D hd]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem Match.apply (h : p.Match D E) (x : Draw Λ W) :
    p.reduced w D (p.view x) = (w.posterior D x).map p.view := by
  have he : D.same (p.lift (p.view x)) x := (h ..).mpr (by rw [p.right]; exact E.self _)
  rw [reduced,Kernel.comap_apply,Kernel.map_apply _ p.measurable,w.same D he]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem Match.stationary (h : p.Match D E) [IsProbabilityMeasure w.law] :
    p.reduced w D ∘ₘ w.law.map p.view = w.law.map p.view := by
  ext s hs
  refine Eq.trans ?_ (congrArg (fun μ : Measure (Draw Λ W) => μ.map p.view s)
    (w.stationary D))
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) p.measurable,Measure.map_apply p.measurable hs,
    Measure.bind_apply (p.measurable hs) (Kernel.aemeasurable _)]
  exact lintegral_congr fun x => by rw [h.apply,Measure.map_apply p.measurable hs]

end Project

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
