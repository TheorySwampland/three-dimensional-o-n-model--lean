module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Cube.Mirror

/-! A separated word of positive windows carries the product of their
masses. Only windows of opposite signs need to be separated, and a
window may have zero mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose mirrorDose)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem mass_mirror (i : Fin 3) (k : ℤ) (v : Dose) :
    mass (mirrorDose i k v) = mass v :=
  sum_mirrorDose i k v (fun _ => 1)

theorem mass_spot (x : Point 2) (a : Stage) : mass (spot x a) = 1 :=
  (cube_prob a.2 x a.1).2

theorem mass_nonneg {v : Dose} (hv : 0 ≤ v) : 0 ≤ mass v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hv i) zero_le_one

theorem sample_mass (L : List Dose) (C : ℝ) :
    sample L (fun _ => C) = C * (L.map mass).prod := by
  induction L with
  | nil => simp only [sample, List.map_nil, List.prod_nil, mul_one]
  | cons w L ih =>
    simp only [sample, ih, List.map_cons, List.prod_cons, mass, sum, mul_one, ← Finset.sum_mul]
    exact mul_left_comm _ _ _

private theorem mass_bound_of_site {δ C : ℝ} (h : SeparatedBound ν z)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ P N : List Site,
      (∀ i ∈ P, ∀ j ∈ N, δ ≤ dist (point n i) (point n j)) →
        site ν z n P N ≤ (P.length.factorial : ℝ) * C^P.length) :
    ∀ᶠ n : ℕ in atTop, ∀ P N : List Dose, Pos P → Pos N →
      (∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point n i) (point n j)) →
      |(table ν z n P N).re| ≤ (P.length.factorial : ℝ) * C^P.length *
        (P.map mass).prod * (N.map mass).prod := by
  filter_upwards [hs] with n hn P N hP hN hd
  rw [table_sample, abs_of_nonneg (sample_nonneg hP (fun p _ =>
    sample_nonneg hN (fun q _ => site_nonneg h.free z n p q))),
    mul_right_comm _ _ (N.map mass).prod, ← sample_mass P, ← sample_mass N]
  refine sample_mono hP fun p hp => sample_mono hN fun q hq => ?_
  rw [← hp.length_eq]
  refine hn p q fun i hi j hj => ?_
  obtain ⟨u,hu,hi'⟩ := hp.mem hi
  obtain ⟨v,hv,hj'⟩ := hq.mem hj
  exact hd u hu v hv i hi' j hj'

theorem mass_bound_on (h : SeparatedBound ν z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ P N : List Dose, Pos P → Pos N →
      (∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point n i) (point n j)) →
      |(table ν z n P N).re| ≤ (P.length.factorial : ℝ) * C^P.length *
        (P.map mass).prod * (N.map mass).prod := by
  obtain ⟨C,hC,hs⟩ := site_dist_bound_on h hδ
  exact ⟨C,hC,mass_bound_of_site h hs⟩

theorem mass_bound (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P N : List Dose, Pos P → Pos N →
      (∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point n i) (point n j)) →
      |(table ν z n P N).re| ≤ (P.length.factorial : ℝ) * (8 * Ring.factor Δ δ)^P.length *
        (P.map mass).prod * (N.map mass).prod :=
  mass_bound_of_site h.separated (site_dist_bound h hg hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
