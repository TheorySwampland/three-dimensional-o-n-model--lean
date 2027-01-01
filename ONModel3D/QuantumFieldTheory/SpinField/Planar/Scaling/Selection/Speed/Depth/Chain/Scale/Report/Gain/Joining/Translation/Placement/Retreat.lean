module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Ratio
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The actual fine-scale coupling, with the limiting field shrunk, is also a valid coupling at the initial price scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Equator.Rigid (axialUnit normalizedLaw)
open NonGaussian
open Recovery.Strong.Mesh (field)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing} {m L : ℕ}
    {D : Field 2 → Field 2} {V : Set (Point 2)}

open Experiment.Reading (shrink reciprocalWidth)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Field (adjusted factor_limit)
open Carrier.Spin.Joint (readerScale readerScale_limit readerScale_eq)
open Recovery.Plane (Realization)
variable {Δ : ℝ} {k : ℕ} {j : ℕ → ℕ}

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {π : ℕ → X → SpinConfiguration 2} {G : X → Field 2}

theorem transfer_limit {f g : ℕ → X → ℝ} {x : X → ℝ} {a b : ℕ → ℝ} {u : ℝ}
    (hu : u ≠ 0) (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 u))
    (hf : TendstoInMeasure ρ f atTop x) (hm : ∀ i, Measurable (g i))
    (he : ∀ᶠ i in atTop, ∀ ξ, b i * g i ξ = a i * f i ξ) : TendstoInMeasure ρ g atTop x := by
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun i => (hm i).aestronglyMeasurable)).mpr ?_
  intro n hn
  obtain ⟨m,hk,hh⟩ := (hf.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  have ht := hn.tendsto_atTop.comp hk.tendsto_atTop
  refine ⟨m,hk,?_⟩
  filter_upwards [hh] with ξ hξ
  have h := ((ha.comp ht).mul hξ).div (hb.comp ht) hu
  rw [mul_div_cancel_left₀ _ hu] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually he,ht.eventually (hb.eventually_ne hu)] with i hi hne
  exact (div_eq_iff hne).mpr ((hi ξ).symm.trans (mul_comm ..))

theorem retreat (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (hg : 0 < Uniqueness.Rank.Radial.Wall.Read.gain Q)
    (hj : Tendsto j atTop (Chain.axis ν S p Q m L)) (k : ℕ)
    (hr : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => sample hν S m L (j i-k))) :
    Realization ρ ν.toMeasure (normalizedLaw Q) π ((shrink Δ m)^[k] ∘ G)
      (fun i => sample hν S m L (j i)) := by
  have hw (i) : Measurable (sample hν S m L (j i)) := (lattice_scaled hS _ _).1
  refine ⟨hr.mesh,(shrink_preserves hΔ m k).comp hr.field,hw,fun f => ?_⟩
  obtain ⟨g,he⟩ := shrink_pulls Δ m k f
  obtain ⟨ha,hb⟩ := unit_limit hν hS hp hQ hc hm hΔ hj k
  simp only [Function.comp_apply,he]
  refine transfer_limit (div_pos c.property hg).ne' ha hb (hr.limit g)
    (fun i => (continuous_eval_const f).measurable.comp
      ((hw i).comp (hr.mesh i).measurable)) ?_
  have ht : Tendsto j atTop atTop := hj.mono_right inf_le_left
  filter_upwards [ht.eventually (eventually_ge_atTop k)] with i hi ξ
  rw [adjusted_eq hν hS Δ m L hi,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
