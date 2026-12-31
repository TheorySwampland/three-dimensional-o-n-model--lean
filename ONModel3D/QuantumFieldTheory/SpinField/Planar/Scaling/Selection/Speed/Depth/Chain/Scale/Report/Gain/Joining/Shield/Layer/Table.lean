module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Render

/-! A positive array in the private experiment supplies a section
of its projection. Only coordinates of this projection enter the
fixed evidence and the local increment. -/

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
open Carrier.Balance (Image)
open Frontier (Bounded)
variable {ν : ProbabilityMeasure Ω} {π : W → Word (F × C × E) N}

structure Table (w : Weight Λ W) (ν : ProbabilityMeasure Ω)
    (π : W → Word (F × C × E) N) (P : Recovery.Letter.Sensor F 0 ℓ)
    (K : F → Law C) (J : C → Law E) where
  law : Ω → Law W
  readout : ∀ σ, Image (law σ) (full K J (family P σ)) π
  sample : ∀ f : Draw Λ W → ℝ, Bounded f →
    (∫ x, f x ∂w.law) = ∫ σ, (law σ).mean (fun y => f (read Λ σ,y)) ∂ν.toMeasure

structure Factors (π : W → Word (F × C × E) N) (u : Probe Λ W)
    (D : Evidence W) (ℓ : ℕ) (S : Set Site) (T : Finset Site) (i : ↥(box N)) (t : ℕ) : Prop where
  miss : i.val ∉ S
  adds : u.known.Adds D
  away : ∀ j ∈ D.pins, index 0 ℓ j ∉ T
  fixed : ∀ x y, same (mask S) (π x) (π y) → D.code x y
  shown : ∀ x y, u.known.code x y → ∀ j : ↥(box N), j.val ∈ StatisticalMechanics.move i.val (box t) →
    (π x j).2 = (π y j).2 ∧ (j.val ∈ S → (π x j).1 = (π y j).1)
  reading : ∀ x y : Draw Λ W, u.known.same x y → (π x.2 i).1 = (π y.2 i).1 →
    u.read.view x = u.read.view y

namespace Table

variable (a : Table w ν π P K J) (h : Factors π u D ℓ S T i t)

omit [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSpace C] [MeasurableSpace E]
    [MeasurableSingletonClass F] [MeasurableSingletonClass C] [MeasurableSingletonClass E]
    [MeasurableSingletonClass W] in
include a in
theorem onto : Function.Surjective π := (a.readout (Stress.Fixed.exterior 0)).surj

def render : Render u D ℓ S T i t F C E where
  lift := Function.surjInv a.onto
  miss := h.miss
  outside σ τ hτ x y he := by
    refine ⟨fun j hj => hτ _ (h.away _ hj),h.fixed _ _ ?_⟩
    rwa [Function.surjInv_eq a.onto,Function.surjInv_eq a.onto]
  shown x y he := by
    have ht := h.shown _ _ he
    rwa [Function.surjInv_eq a.onto,Function.surjInv_eq a.onto] at ht
  reading σ τ x y he hx := by
    refine h.reading _ _ he ?_
    change (π (Function.surjInv a.onto x) i).1 = (π (Function.surjInv a.onto y) i).1
    rwa [Function.surjInv_eq a.onto,Function.surjInv_eq a.onto]

end Table

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
