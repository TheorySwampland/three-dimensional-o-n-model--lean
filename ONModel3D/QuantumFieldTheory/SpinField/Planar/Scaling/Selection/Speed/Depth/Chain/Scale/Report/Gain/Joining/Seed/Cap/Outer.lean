module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Strip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Use the exterior product of the true private experiment itself.
All dependence on the finite normalizer is explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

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
open Model
open Real (exp)

variable [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G)
    {j : ι} {v : Site} {R : ℕ}

open Stress.Fixed.Construction.Mesh.Root
variable {H d C D M : ℝ} {B : ℕ → ℝ} {k start j' : ℕ}

open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root.Block (region)
variable {p Z : ℝ} {r : ℕ}

def outer (j : ι) (p : ℝ) (v : Site) (r : ℕ) (σ : Ω) :=
  if h : ∀ i ∈ box r, v+i ∈ (f.layout j).leaf then
    Extract.outer (f.rows j) (f.prices j) (Extract.place h) p (Extract.reverse m (y.L j) v σ)
  else 0

def normalizer (f : Family ι A ν m) (t : Balance.Track A ρ J b G) (j : ι) :=
  Extract.normalizer f.free (f.rows j) t (f.prices j)

omit [Nonempty A] in
theorem outer_measurable (h : Extract.Plane (f.rows j) (y.P j) v r) (hp : 0 < p) :
    Measurable (outer y j p v r) := by
  unfold outer
  simp only [dite_eq_left h.room]
  exact (Extract.outer_bounded (f.rows j) (f.prices j) (Extract.place h.room) hp).1.comp
    (StatisticalMechanics.continuous_shift _).measurable

omit [Nonempty A] in
theorem outer_pos (h : Extract.Plane (f.rows j) (y.P j) v r) (hp : 0 < p) (σ) :
    0 < outer y j p v r σ := by
  rw [outer,dite_eq_left h.room]
  exact Extract.outer_pos _ _ _ hp _

omit [Nonempty A] in
theorem outside (h : Extract.Plane (f.rows j) (y.P j) v r) (p : ℝ) :
    DependsOn (outer y j p v r) (region 0 (y.L j) (box (combine r m)) : Set Site)ᶜ := by
  intro σ τ he
  rw [outer,outer,dite_eq_left h.room,dite_eq_left h.room]
  exact h.remote_eq (f.prices j) p σ τ (fun w hw => he w fun hm => hw (Block.mem_region.mp hm))

theorem scaled (h : Extract.Plane (f.rows j) (y.P j) v r) (hp : 0 < p)
    (hz : 0 < normalizer f t j) (σ : Ω) :
    (y.field t h).G σ = p / normalizer f t j * outer y j p v r σ := by
  rw [outer,dite_eq_left h.room]
  change Extract.outer (f.rows j) (f.prices j) _ (normalizer f t j) _ = _
  unfold Extract.outer
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
