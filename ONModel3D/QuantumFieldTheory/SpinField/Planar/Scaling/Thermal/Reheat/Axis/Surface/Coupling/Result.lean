module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling

/-! One coupling realizes all original thermal rows and all tests of the limiting field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Critical Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Recovery Recovery.Block Recovery.Block.Coupling
open Recovery.Cell (Row atom read)
open Recovery.Strong.Mesh (field)
open Recovery.Limit (weight_nonneg continuous_weight locally_constant off_zero)
open scoped Topology ENNReal

local notation "Ω" => SpinConfiguration 2

variable {ν : ℕ → ProbabilityMeasure Ω} {S : LatticeFamily}
    {a z : ℕ → Spacing} {μ : FieldLaw 2} {b : ℕ → Cut}

open Recovery.Block.Coupling.Convergence (error error_bound measurable_error)
open StatisticalMechanics.PhaseDiagram

namespace Matching

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {Y : Field 2 → ℝ}

theorem lattice (hS : IsRawField S)
    (h : Tendsto (fun n => law (ν n) S (fun _ => z n) (a n)) atTop (𝓝 μ))
    (hb : Generates Set.univ μ b)
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = (ν n).toMeasure)
    (hy : Continuous Y) (hY : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    Tendsto (fun n => ∫ ξ, error μ b Y j (field S (fun _ => z n) (a n) (π n ξ)) ∂ρ)
      atTop (𝓝 (∫ ω, error μ b Y j ω ∂μ.toMeasure)) := by
  have hm := measurable_error μ b hy.measurable j
  have hc (ω : Field 2) (hw : 0 < Recovery.Limit.weight b j ω) :
      ContinuousAt (error μ b Y j) ω := by
    let t := Strong.Record.mean μ b j Y (read b j ω)
    have ht : ContinuousAt (fun η => |Y η - t|) ω :=
      (hy.continuousAt.sub continuousAt_const).abs
    refine ht.congr ?_
    filter_upwards [Recovery.Limit.locally_constant hw] with η he
    simp only [error,he,t]
  refine (lattice_integral hS h hb hm hc zero_le_one
    (error_bound μ b hY j)).congr' (.of_forall fun n => ?_)
  have hF : Measurable (field S (fun _ => z n) (a n)) := (lattice_scaled hS (fun _ => z n) (a n)).1
  have he := integral_map (μ := ρ) (hp n).aemeasurable (hm.comp hF).aestronglyMeasurable
  rw [hl n] at he
  exact he

variable [IsProbabilityMeasure ρ]

theorem convergence (hS : IsRawField S)
    (h : Tendsto (fun n => law (ν n) S (fun _ => z n) (a n)) atTop (𝓝 μ))
    (hb : Generates Set.univ μ b)
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = (ν n).toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (hr : ∀ j : ℕ, Tendsto (fun n => ρ.real {ξ |
      read b j (G ξ) ≠ read b j (field S (fun _ => z n) (a n) (π n ξ))}) atTop (𝓝 0))
    (f : SpinTest 2) :
    TendstoInMeasure ρ (fun n ξ => field S (fun _ => z n) (a n) (π n ξ) f) atTop (fun ξ => G ξ f) := by
  let F (n : ℕ) := field S (fun _ => z n) (a n) ∘ π n
  have hF (n) : Measurable (F n) :=
    (show Measurable (field S (fun _ => z n) (a n)) from (lattice_scaled hS (fun _ => z n) (a n)).1).comp (hp n)
  refine angle hF hG (fun Y hy hY => ?_) f
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ =>
    he.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro ε he
  have he' : 0 < ε / 3 := by linarith
  obtain ⟨j,hj⟩ := ((Convergence.limit hb hy.measurable hY).eventually_lt_const he').exists
  have ht := (lattice hS h hb hp hl hy hY j).eventually_lt_const hj
  have hs := integral_map (μ := ρ) hG.aemeasurable
    (Convergence.measurable_error μ b hy.measurable j).aestronglyMeasurable
  rw [hg] at hs
  filter_upwards [ht,(hr j).eventually_lt_const he'] with n hn hn'
  refine (Convergence.compare μ b (hF n) hG hy.measurable hY j).trans_lt ?_
  rw [← hs]
  unfold F
  simp only [Function.comp_apply]
  linarith only [hn,hn',hj]

end Matching

/-- Realize all rows of a heated limit against the same continuum field. -/
theorem exists_realization {u : ℕ → Length.Band} (hS : IsRawField S)
    (h : Reheat.Realization S u a z μ) :
    ∃ ρ : Measure Recovery.Block.Coupling.Space, IsProbabilityMeasure ρ ∧
      ∃ (π : ℕ → Recovery.Block.Coupling.Space → Ω)
        (G : Recovery.Block.Coupling.Space → Field 2),
        Surface.Realization ρ u μ π G (fun n => field S (fun _ => z n) (a n)) := by
  obtain ⟨b,hb⟩ := Recovery.Block.generates Set.univ μ
  obtain ⟨ρ,hρ,hg,hl,hr⟩ := Matching.realization (ν := fun i => XY.freeState (u i)) hS h.field.1 hb
  exact ⟨ρ,hρ,sample,Prod.fst,fun n => ⟨measurable_sample n,hl n⟩,⟨measurable_fst,hg⟩,
    fun n => (lattice_scaled hS (fun _ => z n) (a n)).1,
    Matching.convergence (ν := fun i => XY.freeState (u i)) hS h.field.1 hb measurable_sample hl measurable_fst hg hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
