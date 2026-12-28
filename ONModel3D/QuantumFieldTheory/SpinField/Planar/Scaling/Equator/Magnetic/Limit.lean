module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! Compare a point reading with a fixed bump average. The normalization
by the product of the exact grid masses permits using just the mixed
moment limit on the given sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.Magnetic (mass_limit average)
open FirstZero.Ball (RealWord word_limit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {a : ℕ → Spacing} {z : UnitFn} {M : MomentFamily 2} {K : Kernel 2}
    {n : ℕ} {x : ℕ → Fin n → Site} {y : Config 2 n}

/-- The averaging step also applies to a different spin state at every spacing. -/
theorem close_window {ρ : ℕ → State} (hS : IsRawField S) (ha : Vanishing a)
    (h : HasFieldLimit atTop (fun k => law (ρ k) S z (a k)) μ) (l : Fin n → Fin 2)
    {δ ε : ℝ} {f : Fin n → RealTest} (hf : ∀ i, IsUnitBumpAt (f i) (y i) δ)
    (hε : 0 < ε) (c : ℕ → ℝ)
    (hu : ∀ᶠ k in atTop, ∀ u : Fin n → Site, (∀ i, dist (position (a k) (u i)) (y i) ≤ δ) →
      |(z (a k)).val ^ n * spinMoment (ρ k) l u - c k| ≤ ε / 2) :
    ∀ᶠ k in atTop, dist (c k) (RealWord μ l f) < ε := by
  let m (k : ℕ) := ∏ i, gridMass (a k) (f i)
  let F (k : ℕ) := RealWord (law (ρ k) S z (a k)) l f / m k
  have hm : Tendsto m atTop (𝓝 1) := mass_limit ha hf
  have hw := (h.2 n (fun i => componentTest (l i) (f i))).2.2
  have ht : Tendsto F atTop (𝓝 (RealWord μ l f)) := by
    simpa only [div_one] using! hw.div hm one_ne_zero
  filter_upwards [hu, hm.eventually_const_lt zero_lt_one,
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with k hk hp hd
  have hc : dist (c k) (F k) ≤ ε / 2 := by
    rw [dist_comm, Real.dist_eq, div_sub' hp.ne', mul_comm (m k), abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (average (ρ k) hS z (a k) l hf hk)
  exact (dist_triangle _ (F k) _).trans_lt
    ((add_lt_add_of_le_of_lt hc hd).trans_eq (add_halves ε))

/-- Along a single joint limit, every moving separated tuple samples
the analytic representative of that same limit. -/
theorem tendsto_of_fieldLimit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : HasFieldLimit atTop (fun k => law ν S z (a k)) μ)
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (l : Fin n → Fin 2) (hi : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => (z (a k)).val ^ n * spinMoment ν l (x k)) atTop (𝓝 (K n l y)) := by
  have hp := word_limit hm hk l hi Rotation.radius_tendsto (Rotation.probes_bump y)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := near hν hS ha h l hi hx (half_pos (half_pos hε))
  obtain ⟨j, hj, hj'⟩ := ((Rotation.radius_tendsto.eventually_le_const hδ).and
    (Metric.tendsto_nhds.mp hp _ (half_pos hε))).exists
  have hc := close_window (ρ := fun _ => ν) hS ha h l
    (fun i => (Rotation.probes_bump y j i).mono hj) (half_pos hε)
    (fun k => (z (a k)).val ^ n * spinMoment ν l (x k)) hu
  filter_upwards [hc] with k hd
  exact (dist_triangle _ (RealWord μ l (Rotation.probes y j)) _).trans_lt
    ((add_lt_add hd hj').trans_eq (add_halves ε))

/-- Weak convergence suffices for every nonzero real probe, with no
restriction on the class of meshes realizing the given law. -/
theorem tendsto_of_probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (a k)) atTop (𝓝 μ))
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (l : Fin n → Fin 2) (hi : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => (probeUnit ν S p (a k)).val ^ n * spinMoment ν l (x k)) atTop
      (𝓝 (K n l y)) :=
  tendsto_of_fieldLimit hν hS ha (Selection.probe_limit_of_tendsto hν hS hp ha hl) hm hk l hi hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
