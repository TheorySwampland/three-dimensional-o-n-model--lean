module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Channel

/-! Evaluate a synthetic wall and fine observation under the mixed
sample. Averaging out both completions gives the full law of the
three private coordinates at each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Carrier.Tier (coarse mix)
open Raw (Draw Evidence Weight Probe)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile)
open LayerBridge.Exterior (read)
open Joining.Seed
open scoped Classical ENNReal ProbabilityTheory

namespace Lottery

variable {F C E W : Type} [Fintype F] [Fintype C] [Fintype E]
    [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℓ N t : ℕ} {S : Set Site} {i : ↥(box N)} {Λ T : Finset Site}
    {P : Recovery.Letter.Sensor F 0 ℓ} {K : F → Law C} {J : C → Law E}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {w : Weight Λ W} {u : Probe Λ W} {D : Evidence W}
local notation "Ω" => SpinConfiguration 2

open Carrier (words)
open Reflect.Trial (samples)
open Stress.Fixed.Gap.Report (Test)

namespace Render

variable (g : Render u D ℓ S T i t F C E)
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters (F × C)} {A : ℝ}
    (K : F → Law C) (J : C → Law E)

def pair (σ : Ω) (x : Word (F × C × E) N) :=
  (D.reading.view (read Λ σ,g.lift x),u.read.view (read Λ σ,g.lift x))

def sample (ν : ProbabilityMeasure Ω) (p : Reference.Letters (F × C))
    (P : Recovery.Letter.Sensor F 0 ℓ) :=
  (samples ν p (mix P (Carrier.Tier.coarse P K) S) N ⊗ₘ supplement (K := K) (J := J) (S := S) N) ⊗ₘ g.channel P K

omit [Nonempty F] [Nonempty C] [MeasurableSingletonClass E] [MeasurableSpace E] [Fintype E]
    [Fintype F] [Fintype C] [MeasurableSpace F] [MeasurableSpace C]
    [MeasurableSingletonClass F] [MeasurableSingletonClass C] in
theorem compatible (h : u.known.Adds D) (σ : Ω) (x y : Word (F × C × E) N)
    (he : same (mask S) x y) (hc : (x i).1 = (y i).1) :
    g.pair σ x = g.pair σ y := by
  have hd := g.outside σ σ (fun _ _ => rfl) x y he
  exact Prod.ext (Evidence.view_eq.mpr hd) (g.reading _ _ _ _ (h.same hd) hc)

set_option maxHeartbeats 800000 in
theorem evaluate (h : u.known.Adds D) (hr : (mix P (Carrier.Tier.coarse P K) S).Records ν (words p N))
    {f : Draw Λ W × Draw Λ W → ℝ} (hf : Stress.Fixed.Gap.Report.Test f A) :
    (∫ x, f (g.wall x.1,x.2) ∂g.sample K J ν p P) =
      ∫ σ, (full K J (family P σ)).mean (fun y => f (g.pair σ y)) ∂ν.toMeasure := by
  let H (x : Data F C E N × Draw Λ W) := f (g.wall x.1,x.2)
  have hh : Stress.Fixed.Gap.Report.Test H A := hf.comp ((g.measurable.comp measurable_fst).prodMk measurable_snd)
  let p₁ := conditional (E := E) P K i
  let g₁ := fun x z => u.read.view (g.draw x z)
  let p₂ := fun x : Sample F C N => extra K J (mask S) x.1
  let g₂ := fun _ : Sample F C N => id (α := Word (C × E) N)
  have hm₁ := mass_measurable (E := E) P K i
  have hm₂ := extra_measurable (S := S) (K := K) (J := J) (N := N)
  have hg₂ : ∀ a, Measurable fun x => g₂ x a := fun _ => measurable_const
  have ha := test (p := p₁) (g := g₁) hm₁ g.measurable_read hh
  have hb := test (p := p₂) (g := g₂) hm₂ hg₂ ha
  unfold sample channel supplement
  refine (average (p := p₁) (g := g₁) hm₁ g.measurable_read hh).trans ?_
  refine (average (p := p₂) (g := g₂) hm₂ hg₂ ha).trans ?_
  refine (hr.average hb).trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Recovery.Letter.Sensor.integral_draw]
  let f' := fun y => f (g.pair σ y)
  refine Eq.trans ?_ (one K J (family P σ) (mask S) i f'
    (fun _ _ he hc => congrArg f (g.compatible h σ _ _ he hc)))
  change (mixed K (family P σ) (mask S)).mean _ = _
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => congrArg _ (funext fun z => ?_)))
  have hw : D.same (g.draw ((x,σ),y) Classical.ofNonempty) (g.draw ((x,σ),y) z) :=
    g.outside _ _ (fun _ _ => rfl) _ _ (stable _ _ _ _ _)
  exact congrArg f (Prod.ext (Evidence.view_eq.mpr hw) rfl)

end Render

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
