module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Uniform.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value

/-! A failure of uniform approximation selects separated tuples on
the same dyadic tail. Both readings then converge to the kernel of
their common limiting tuple. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Filter Collision NonGaussian QFTInfra.Foundation
open Return (Tail)
open Harmonic.Spatial (point)
open Cloud (site)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}

private theorem uniform_tuple_on (h : Snapshot ν S z μ U) (k l : ℕ)
    {A : Set (Point 2)} (hA : IsCompact A) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in (U.val : Filter ℕ), ∀ (p : Fin k → Site) (q : Fin l → Site),
      (∀ i ∈ List.ofFn p ++ List.ofFn q, point n i ∈ A) →
      (List.ofFn p ++ List.ofFn q).Pairwise (fun i j => δ ≤ dist (point n i) (point n j)) →
      |site ν z n (List.ofFn p) (List.ofFn q) -
        list U ν z ((List.ofFn p).map (point n)) ((List.ofFn q).map (point n))| ≤ ε := by
  by_contra hn
  obtain ⟨p,q,hpq⟩ := select_pair hn
  simp only [not_imp, not_le] at hpq
  obtain ⟨x,y,hi,ht⟩ := separated_limit (p := p) (q := q) hA hδ
    (hpq.mono fun _ h => h.1) (hpq.mono fun _ h => h.2.1)
  have hr := tendsto_read_on h hi tendsto_id ht
  have hk := tendsto_kernel_on h hi
    (X := fun n => point n ∘ p n) (Y := fun n => point n ∘ q n)
    (fun i => ht (.inl i)) (fun i => ht (.inr i))
  have hd : ε ≤ dist (kernel U ν z x y) (kernel U ν z x y) := by
    refine ge_of_tendsto (hr.dist hk) (hpq.mono fun n hb => ?_)
    simpa only [Real.dist_eq, site, Ring.spinUnit, List.length_ofFn, List.map_ofFn,
      list_ofFn, Spot.read, Spot.signs, id_eq, Spot.value_sum] using hb.2.2.le
  rw [dist_self] at hd
  exact hε.not_ge hd

theorem uniform_on (h : Snapshot ν S z μ U) (k l : ℕ) {A : Set (Point 2)}
    (hA : IsCompact A) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in (U.val : Filter ℕ), ∀ P N : List Site, P.length = k → N.length = l →
      (∀ i ∈ P ++ N, point n i ∈ A) →
      (P ++ N).Pairwise (fun i j => δ ≤ dist (point n i) (point n j)) →
      |site ν z n P N - list U ν z (P.map (point n)) (N.map (point n))| ≤ ε := by
  filter_upwards [uniform_tuple_on h k l hA hδ hε] with n hn P N hp hq
  subst k l
  simpa only [List.ofFn_get] using hn P.get N.get

theorem uniform (h : Sample ν S z μ Δ U) (k l : ℕ) {A : Set (Point 2)}
    (hA : IsCompact A) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in (U.val : Filter ℕ), ∀ P N : List Site, P.length = k → N.length = l →
      (∀ i ∈ P ++ N, point n i ∈ A) →
      (P ++ N).Pairwise (fun i j => δ ≤ dist (point n i) (point n j)) →
      |site ν z n P N - list U ν z (P.map (point n)) (N.map (point n))| ≤ ε :=
  uniform_on h.snapshot k l hA hδ hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
