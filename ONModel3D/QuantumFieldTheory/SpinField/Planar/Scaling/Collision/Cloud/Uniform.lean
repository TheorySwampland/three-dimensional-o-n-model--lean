module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Collision
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value

/-! On a compact set with a positive minimum separation, lattice and
continuum readings agree uniformly. A subsequence of bad tuples would
have a common limit at which the two readings both converge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (Lift point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {k l n : ℕ} {δ ε : ℝ} {A : Set (Point 2)}

theorem nodup_point {P N : List Site} (hδ : 0 < δ)
    (hs : (P ++ N).Pairwise (fun i j => δ ≤ dist (point n i) (point n j))) :
    (P.map (point n) ++ N.map (point n)).Nodup := by
  rw [← List.map_append, List.Nodup, List.pairwise_map]
  exact hs.imp fun h => dist_pos.mp (hδ.trans_le h)

private theorem gap {p : Fin k → Site}
    (hp : (List.ofFn p).Pairwise (fun i j => δ ≤ dist (point n i) (point n j)))
    {i j : Fin k} (hij : i ≠ j) : δ ≤ dist (point n (p i)) (point n (p j)) := by
  rcases lt_or_gt_of_ne hij with h|h
  · exact List.pairwise_ofFn.mp hp h
  · rw [dist_comm]
    exact List.pairwise_ofFn.mp hp h

private theorem gap_sum {p : Fin k → Site} {q : Fin l → Site}
    (hs : (List.ofFn p ++ List.ofFn q).Pairwise
      (fun i j => δ ≤ dist (point n i) (point n j)))
    {i j : Fin k ⊕ Fin l} (hij : i ≠ j) :
    δ ≤ dist (point n (Sum.elim p q i)) (point n (Sum.elim p q j)) := by
  obtain ⟨hp,hq,hm⟩ := List.pairwise_append.mp hs
  rcases i with i|i <;> rcases j with j|j
  · exact gap hp (fun he => hij (congrArg Sum.inl he))
  · exact hm _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · rw [dist_comm]
    exact hm _ (List.mem_ofFn.mpr ⟨j,rfl⟩) _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · exact gap hq (fun he => hij (congrArg Sum.inr he))

private theorem uniform_tuple (h : Input ν S z μ Δ) (k l : ℕ)
    (hA : IsCompact A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Fin k → Site) (q : Fin l → Site),
      (∀ i ∈ List.ofFn p ++ List.ofFn q, point n i ∈ A) →
      (List.ofFn p ++ List.ofFn q).Pairwise (fun i j => δ ≤ dist (point n i) (point n j)) →
      |site ν z n (List.ofFn p) (List.ofFn q) -
        Spot.list ν z ((List.ofFn p).map (point n)) ((List.ofFn q).map (point n))| ≤ ε := by
  rw [eventually_atTop]
  by_contra! bad
  choose v hv p q hm hs hb using bad
  let U (m : ℕ) := Sum.elim (p m) (q m)
  let X (m : ℕ) := point (v m) ∘ U m
  have hc : IsCompact {x : Fin k ⊕ Fin l → Point 2 | ∀ i, x i ∈ A} :=
    isCompact_pi_infinite fun _ => hA
  have hx (m : ℕ) : ∀ i, X m i ∈ A := by
    rintro (i|i)
    · exact hm m _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · exact hm m _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  obtain ⟨Y,_,φ,hφ,hY⟩ := hc.tendsto_subseq (x := X) hx
  have ht := tendsto_pi_nhds.mp hY
  have hi : Function.Injective Y := by
    intro i j he
    by_contra hn
    have hd : δ ≤ dist (Y i) (Y j) :=
      ge_of_tendsto' ((ht i).dist (ht j)) fun m => gap_sum (hs (φ m)) hn
    rw [he,dist_self] at hd
    exact hδ.not_ge hd
  let x := Y ∘ Sum.inl
  let y := Y ∘ Sum.inr
  have he : Sum.elim x y = Y := by funext i; cases i <;> rfl
  have hi' : Function.Injective (Sum.elim x y) := he.symm ▸ hi
  have hv' : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_id
  have hu : Lift atTop (v ∘ φ) (U ∘ φ) (Sum.elim x y) := by
    rw [he]
    exact ht
  have hr := Spot.tendsto_read h hi' (hv'.comp hφ.tendsto_atTop) hu
  have hk := Spot.tendsto_kernel h hi'
    (X := fun m => point (v (φ m)) ∘ p (φ m)) (Y := fun m => point (v (φ m)) ∘ q (φ m))
    (fun i => ht (.inl i)) (fun i => ht (.inr i))
  have hd : ε ≤ dist (Spot.kernel ν z x y) (Spot.kernel ν z x y) := by
    refine ge_of_tendsto' (hr.dist hk) fun m => ?_
    simpa only [Real.dist_eq, site, Ring.spinUnit, List.length_ofFn, List.map_ofFn,
      Spot.list_ofFn, Spot.read, Spot.signs, U, Function.comp_apply, Spot.value_sum] using
      (hb (φ m)).le
  rw [dist_self] at hd
  exact hε.not_ge hd

theorem uniform (h : Input ν S z μ Δ) (k l : ℕ) {A : Set (Point 2)}
    (hA : IsCompact A) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ P N : List Site, P.length = k → N.length = l →
      (∀ i ∈ P ++ N, point n i ∈ A) →
      (P ++ N).Pairwise (fun i j => δ ≤ dist (point n i) (point n j)) →
      |site ν z n P N - Spot.list ν z (P.map (point n)) (N.map (point n))| ≤ ε := by
  filter_upwards [uniform_tuple h k l hA hδ hε] with n hn P N hp hq
  subst k l
  simpa only [List.ofFn_get] using hn P.get N.get

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
