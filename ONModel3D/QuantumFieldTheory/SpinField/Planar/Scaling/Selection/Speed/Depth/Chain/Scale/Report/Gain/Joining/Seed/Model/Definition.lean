module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Source.Initial

/-! One family of finite spin measurements and one chain of private
reports supply all microscopic readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
variable {ι A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family ι A ν m}
    {l : Filter ι}

structure Model (f : Family ι A ν m) (κ : ℝ) where
  L : ι → ℕ
  P : ∀ j, Sensor A 0 (L j)
  q : ι → Letters A
  δ : ι → ℝ
  reported : ∀ j, Reported ν (q j) (P j) κ (δ j)

namespace Model

variable [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G)
    {j : ι} {v : Site} {R : ℕ}

def readings (j : ι) : (f.volume t j).Readings :=
  Reading.readings (f.volume t j) (y.reported j) (Extract.logWeight (f.prices j))

def trial (j : ι) : Experiment (Word A m) (Ω × (f.volume t j).State) :=
  (f.volume t j).seed (y.readings t j)

def field (h : Extract.Plane (f.rows j) (y.P j) v R) :
    Tilt.Field (y.trial t j) v R R (y.L j) :=
  Extract.field f.free (f.rows j) t (f.prices j) (y.reported j) h (y.readings t j)

theorem realizes (h : Extract.Plane (f.rows j) (y.P j) v R)
    {n ℓ : ℕ} (hl : 3 ≤ ℓ) (hn : n ≤ R)
    (hr : combine n m + (ℓ+1+7) ≤ combine R m) :
    (y.field t h).Realizes n ℓ :=
  Extract.realizes f.free (f.rows j) t (f.prices j) (y.reported j) h hl hn hr

def Covers (l : Filter ι) :=
  ∀ v R, ∀ᶠ j in l, Extract.Plane (f.rows j) (y.P j) v R

theorem base (hc : y.Covers l) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ j in l, ∃ u L, ∃ a : Tilt.Field (y.trial t j) 0 R u L,
      κ ≤ a.κ ∧ ∀ i ∈ box R, ∀ b, Real.exp (a.W i b) ∈ Set.Icc (1/2:ℝ) (3/2) := by
  refine .of_forall fun R => ?_
  filter_upwards [hc 0 R] with j h
  exact ⟨R,y.L j,y.field t h,le_rfl,fun i _ b => Extract.exp_bound (f.prices j) (0+i) b⟩

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
