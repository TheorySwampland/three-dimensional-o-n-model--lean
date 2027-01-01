module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Stored
import Mathlib.Tactic.NormNum

/-! In the unexpanded volume the positive factors live on the first
mothers. Their terms never touch the pixel atoms of the first
sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

open NonGaussian Carrier
open UniqueCFT.Report (Law)
open Joining.Experiment (Rows Prices)
open Frontier.Letter.Physical (feed_zero)
open Raw.Exchange (Carries original_carries tilt_carries)
open scoped ENNReal

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {ρ : Tier.Route B (Word B m)} {J₀ : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    (rw₀ : Rows L B) (t : Balance.Track B ρ J₀ b G)
    (p : Prices L B) (hξ : IsFreeBoundaryState betaChi ξ)

local notation "trial" => (rw₀.volume t p hξ)

def slot (L : Layout m) : ↥L.leaf ↪ L.Index where
  toFun z := .inr ⟨(0,z.val),(L.base _).mpr z.property⟩
  inj' _ _ he := Subtype.ext (congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj he)))

def value (p : Prices L B) (z : ↥L.leaf) (x : Draw L.region (L.State B U)) :=
  p.factor z (L.input x.2 z.val)

omit [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] [Nonempty U] in
theorem value_eq (σ : Layer.Sensor L) (p : Prices L B) (b : U → B) (z : ↥L.leaf)
    (x y) (he : (board σ b).Inputs (slot L z) x y) : value p z x = value p z y := by
  have hf := Layer.Sensor.feed_eq (z := ⟨(0,z.val),(L.base _).mpr z.property⟩) he
  rw [feed_zero,feed_zero] at hf
  exact congrArg (p.factor z) hf

def weight := ∫ x, (trial).tilt.factor x ∂(trial).base.law

def bias (σ : Layer.Sensor L) : Bias (board σ b) :=
  Bias.factors (slot L) (value p) (weight rw₀ t p hξ) (value_eq σ p b)

theorem upper (σ : Layer.Sensor L) :
    ∀ i ∈ (bias rw₀ t p hξ σ).terms, 0 < L.level i := by
  intro i hi
  obtain ⟨z,_,rfl⟩ := mem_map.mp hi
  exact Nat.succ_pos _

theorem base : Carries (trial).base ξ (rw₀.book t) (fun _ => 1) :=
  original_carries ξ (rw₀.rows t)

theorem actual (σ : Layer.Sensor L) :
    Carries (trial).weight ξ (rw₀.book t) (bias rw₀ t p hξ σ).weight := by
  have hp : 0 < weight rw₀ t p hξ := (trial).tilt.mean_pos (trial).base
  intro x
  refine (tilt_carries (base rw₀ t p hξ) (trial).tilt x).trans ?_
  apply congrArg
  refine (one_mul _).trans ?_
  exact (Bias.factors_weight (slot L) (value p) hp (value_eq σ p b) x
    (fun z => (show (0:ℝ) ≤ 1/2 by norm_num).trans (p.bounds z _).1)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
