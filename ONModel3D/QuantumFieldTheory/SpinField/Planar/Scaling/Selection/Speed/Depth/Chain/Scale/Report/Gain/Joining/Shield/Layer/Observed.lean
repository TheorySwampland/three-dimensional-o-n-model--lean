module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Render
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Canonical

/-! A fixed completion of the unknown fine letters produces the
wall. Its known record determines all the active letters near the
center, independently of the private dummy coins. -/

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

namespace Render

variable (g : Render u D ℓ S T i t F C E)

def draw (x : Data F C E N) (z : F) : Draw Λ W :=
  (read Λ x.1.2,g.lift (finish S x z))

def wall (x : Data F C E N) : Draw Λ W :=
  D.reading.view (g.draw x Classical.ofNonempty)

omit [Fintype W] [MeasurableSingletonClass W] [Nonempty F] [Nonempty C] in
theorem measurable_draw (z : F) : Measurable fun x => g.draw x z := by
  let h (p : Word (F × C) N × Word (C × E) N) :=
    g.lift (merge (mask S) (p.1,p.2,fun _ => z))
  have hr : Measurable (fun x : Data F C E N => read Λ x.1.2) :=
    (Finset.measurable_restrict Λ).comp measurable_fst.snd
  exact hr.prodMk ((measurable_of_finite h).comp (measurable_fst.fst.prodMk measurable_snd))

omit [Nonempty C] in
theorem measurable : Measurable g.wall :=
  D.reading.measurable.comp (g.measurable_draw _)

omit [Fintype F] [Fintype C] [Fintype E] [Nonempty C] [MeasurableSpace F]
    [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem exterior : Grade.Outside ℓ T g.wall := by
  intro x τ hτ
  exact Raw.Evidence.view_eq.mpr (g.outside _ _ hτ _ _ (stable _ _ _ _ _))

omit [Fintype F] [Fintype C] [Fintype E] [Nonempty C] [MeasurableSpace F]
    [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem keep (h : u.known.Adds D) (x : Data F C E N) (z : F) :
    u.known.same (g.draw x z) (g.wall x) :=
  h.same ((g.outside _ _ (fun _ _ => rfl) _ _ (stable _ _ _ _ _)).trans (D.kept _))

omit [Fintype F] [Fintype C] [Fintype E] [Nonempty C] [MeasurableSpace F]
    [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem active (h : u.known.Adds D) (x y : Data F C E N)
    (he : u.known.same (g.wall x) (g.wall y)) :
    Grade.Active S i.val t x.1.1 y.1.1 := by
  intro j hj
  let z : F := Classical.ofNonempty
  have h₁ := (g.keep h x z).trans (he.trans (g.keep h y z).symm)
  obtain ⟨ha,hb⟩ := g.shown _ _ h₁.2 j hj
  constructor
  · intro hs
    simpa only [finish,merge,complete,mask,decide_eq_true hs,ite_true] using hb hs
  intro hs
  simpa only [finish,merge,complete,mask,decide_eq_false hs,Bool.false_eq_true,ite_false] using
    congrArg Prod.fst ha

end Render

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
