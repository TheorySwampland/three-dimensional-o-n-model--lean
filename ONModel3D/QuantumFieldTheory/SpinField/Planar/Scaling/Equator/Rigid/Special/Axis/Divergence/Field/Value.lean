module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Freeze
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Value
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Finest
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The value of the lattice divergence at the law moved by a dilation is the
square of the norm of the divergence vector at the corresponding time. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Pair.Physical (increment value slope)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open Selection.Observation.Estimate.Discrete.Change
open Displacement (InBox)
open scoped Topology

theorem widths_map : map Subtype.val widths = 𝓝[>] (0:ℝ) := by
  refine map_comap_of_mem ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ⟨⟨ε,hε⟩,rfl⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ} {C γ c H b α κ : ℝ}

/-- The norm of the lattice divergence at the distance ρ. -/
theorem level_limit (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hg : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hq : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b) {ρ : ℝ} (hρ : 0 < ρ) (j : Fin 3) :
    Tendsto (fun i => (n i:ℝ)^4 * Shell.mirror ν (Displacement.divergence (finest W ν Y k A α κ (n i)) j)
      ⌊ρ*n i⌋₊) atTop
      (𝓝 ‖divergence (stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A) (Pi.single 0 ρ)
        (Pi.single (Equiv.swap 0 2 j) 1)‖) := by
  obtain ⟨δ,D,hδ,_,hf⟩ := freeze_far (W := W) (Y := Y) hν hg hA hq hU hr hρ
  let g (ε : Spacing) := ‖divergence (wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε) (Pi.single 0 ρ)
    (Pi.single (Equiv.swap 0 2 j) 1)‖
  let f (ε : ℝ) : ℝ := if h : 0 < ε then g ⟨ε,h⟩ else 0
  have hfg : f ∘ Subtype.val = g := funext fun ε => dite_eq_left ε.property
  have hb : Tendsto (fun ε : ℝ => D * ε^δ + D * ε) (𝓝[>] 0) (𝓝 0) := by
    have ht := Response.Coarse.tendsto_spacing
    have h := ((ht.rpow_const (Or.inr hδ.le)).const_mul D).add (ht.const_mul D)
    rwa [Real.zero_rpow hδ.ne',mul_zero,add_zero] at h
  let τ := min 1 (ρ/2)
  have hτ : 0 < τ := lt_min one_pos (half_pos hρ)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτρ : τ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  let N (ε : ℝ) (i : ℕ) := (n i:ℝ)^4 * Shell.mirror ν (Displacement.divergence
    (Grid.Net.reading W ν Y k ((n i:ℝ)*ε) (depth A ε)) j) ⌊ρ*n i⌋₊
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε^η ≤ d*τ := by
    rw [← widths_map]
    exact widths_small K.rate (mul_pos K.room hτ)
  have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, Tendsto (N ε) atTop (𝓝 (f ε)) ∧
      ∀ᶠ i in atTop, |(n i:ℝ)^4 * Shell.mirror ν (Displacement.divergence (finest W ν Y k A α κ (n i)) j)
        ⌊ρ*n i⌋₊ - N ε i| ≤ D * ε^δ + D * ε := by
    filter_upwards [hf,hsmall,Pair.Physical.finest hν hS hp hn' hl' W Y k hk hg hA hρ j,
      Response.Coarse.positive] with ε h₁ h₂ h₃ hε
    obtain ⟨L,hL,hN⟩ := h₃ hε
    have h₄ := slope_norm r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hτ hτ₁ hτρ (ε := ⟨ε,hε⟩) h₂ j
    rw [show f ε = L from (dite_eq_left hε).trans (tendsto_nhds_unique h₄ hL)]
    exact ⟨hN,(hn'.eventually h₁).mono fun i hi => hi j⟩
  obtain ⟨L,hfL,hL⟩ := Pair.Physical.agreement hb h₁
  have h₂ : Tendsto g widths (𝓝 L) := by
    rw [← widths_map,tendsto_map'_iff,hfg] at hfL
    exact hfL
  have h₃ := (divergence_limit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hρ
    (Pi.single (Equiv.swap 0 2 j) 1)).norm
  rwa [tendsto_nhds_unique h₂ h₃] at hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
