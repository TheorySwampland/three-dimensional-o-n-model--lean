module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Cascade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Visit

/-! Represent a physical pair of observations by one word of
adjacent letters and the remaining private tail. The wall can use
exterior angles. The expense of the center uses one missing letter. -/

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

abbrev Sample (F C : Type) (N : ℕ) := Word (F × C) N × Ω
abbrev Data (F C E : Type) (N : ℕ) := Sample F C N × Word (C × E) N

def mask (S : Set Site) (i : ↥(box N)) := decide (i.val ∈ S)

structure Render (u : Probe Λ W) (D : Evidence W) (ℓ : ℕ)
    (S : Set Site) (T : Finset Site) (i : ↥(box N)) (t : ℕ) (F C E : Type) where
  lift : Word (F × C × E) N → W
  miss : i.val ∉ S
  outside : ∀ σ τ : Ω, (∀ j, index 0 ℓ j ∉ T → τ j = σ j) →
    ∀ x y, same (mask S) x y → D.same (read Λ τ,lift x) (read Λ σ,lift y)
  shown : ∀ x y, u.known.code (lift x) (lift y) →
    ∀ j : ↥(box N), j.val ∈ StatisticalMechanics.move i.val (box t) →
      (x j).2 = (y j).2 ∧ (j.val ∈ S → (x j).1 = (y j).1)
  reading : ∀ σ τ : Ω, ∀ x y, u.known.same (read Λ σ,lift x) (read Λ τ,lift y) →
    (x i).1 = (y i).1 → u.read.view (read Λ σ,lift x) = u.read.view (read Λ τ,lift y)

def family (P : Recovery.Letter.Sensor F 0 ℓ) (σ : Ω) (j : ↥(box N)) := P.read σ j.val

def finish (S : Set Site) (x : Data F C E N) (z : F) :=
  merge (mask S) (x.1.1,x.2,fun _ => z)

def conditional (P : Recovery.Letter.Sensor F 0 ℓ) (K : F → Law C) (i : ↥(box N))
    (x : Data F C E N) := (P.read x.1.2 i.val).posterior K (x.1.1 i).2

omit [MeasurableSingletonClass F] [Nonempty F] [Nonempty C] [Fintype E] [MeasurableSingletonClass E] in
theorem mass_measurable (P : Recovery.Letter.Sensor F 0 ℓ) (K : F → Law C)
    (i : ↥(box N)) (z : F) :
    Measurable (fun x : Data F C E N => (conditional P K i x).mass z) := by
  have hm : Measurable (fun x : Data F C E N => (x.1.1 i).2) :=
    (measurable_pi_apply i |>.comp measurable_fst.fst).snd
  simp only [conditional,Law.posterior_mass]
  exact (((P.measurable _ _).comp measurable_fst.snd).mul
    ((measurable_of_finite _).comp hm)).div
      (Finset.measurable_sum _ fun a _ =>
        ((P.measurable _ a).comp measurable_fst.snd).mul ((measurable_of_finite _).comp hm))

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
