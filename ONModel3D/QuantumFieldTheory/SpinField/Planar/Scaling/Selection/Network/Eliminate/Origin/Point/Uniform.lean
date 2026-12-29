module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point

open Critical Filter MeasureTheory NonGaussian Stress
open QFTInfra.Foundation
open Stress.Fixed (prediction)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Equator.Rigid (normalizedLaw axialUnit)
open Stress.Insertion.Radial (Word)
open Sample (outsideSites)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {r : ℕ → ℕ} {R M : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hR : 0 < R) (hsmall : R < 1/64)
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R))
    (X : ∀ i, Wall.Test (r i)) (hM : 0 ≤ M)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)

def kernel (a : ℕ → Spacing) (X : ∀ i, Wall.Test (r i))
    (w : Word) (i : ℕ) (y : Fin w.length → Site) : ℝ :=
  ∫ σ, (X i).val σ * spinWord (axialUnit hν) (a i) w.label y σ ∂ν.toMeasure

include ha in
theorem sites_limit (w : Word) (j : Fin w.length) :
    Tendsto (fun i => Recovery.location (a i) (outsideSites (a i) w j))
      atTop (𝓝 (w.outer j)) :=
  tendsto_pi_nhds.mp (Equator.Magnetic.rounded_limit ha
    (Y := fun _ => w.outer) tendsto_const_nhds) j

include hν hS hp hQ ha hl hR hsmall hr X hM hx

theorem compact (w : Word) {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ c : ℝ, Tendsto (fun i => kernel hν a X w i (outsideSites (a i) w))
      (U : Filter ℕ) (𝓝 c) := by
  obtain ⟨B,hB⟩ := word_bound hν hS hp hQ ha hl hR hsmall hr X hM hx
    w.label w.outer_distinct w.outside (sites_limit ha w)
  let f := fun i => kernel hν a X w i (outsideSites (a i) w)
  have hm : Set.Icc (-B) B ∈ U.map f :=
    Ultrafilter.mem_map.mpr ((hB.filter_mono hu).mono fun _ hi => abs_le.mp hi)
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨c,hc⟩

/-- At a fixed separated exterior word the dependence on the rounded
sites is uniform despite the absence of a pointwise bound on the source. -/
theorem uniform (w : Word) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ i in atTop, ∀ y : Fin w.length → Site,
      (∀ j, dist (position (a i) (y j)) (w.outer j) ≤ δ) →
      |kernel hν a X w i y - kernel hν a X w i (outsideSites (a i) w)| ≤ ε := by
  by_contra hf
  have hb (n : ℕ) : ∃ i ≥ n, ∃ y : Fin w.length → Site,
      (∀ j, dist (position (a i) (y j)) (w.outer j) ≤ 1/((n:ℝ)+1)) ∧
      ε < |kernel hν a X w i y - kernel hν a X w i (outsideSites (a i) w)| := by
    by_contra! h
    exact hf ⟨1/((n:ℝ)+1),by positivity,eventually_atTop.mpr ⟨n,h⟩⟩
  choose k hk y hy hbad using hb
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hu (j) : Tendsto (fun n => Recovery.location (a (k n)) (y n j))
      atTop (𝓝 (w.outer j)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => hy n j) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hd := word_limit hν hS hp hQ (a := a ∘ k) (r := r ∘ k) (ha.comp ht)
    (hl.comp ht) hR hsmall (hr.comp ht) (fun n => X (k n)) hM (ht.eventually hx)
    w.label w.outer_distinct w.outside (u := y) (v := fun n => outsideSites (a (k n)) w)
    hu (fun j => (sites_limit ha w j).comp ht)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hd ε he).exists
  rw [Real.dist_eq,sub_zero] at hn
  exact (hbad n).not_ge hn.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point
end
