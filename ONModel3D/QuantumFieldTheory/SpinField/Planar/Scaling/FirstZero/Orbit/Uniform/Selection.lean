module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Uniform

/-! Compactness supplies a limit on the selected ultrafilter itself.
The distance assumption separates all limiting labels, including
labels of the same sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Filter Collision NonGaussian QFTInfra.Foundation
open Return (Tail)
open Harmonic.Spatial (Lift point)
open scoped Topology

variable {U : Tail}

theorem select_pair {A B : Type*} [Nonempty A] [Nonempty B] {P : ℕ → A → B → Prop}
    (h : ¬ ∀ᶠ n in (U.val : Filter ℕ), ∀ p q, P n p q) :
    ∃ (p : ℕ → A) (q : ℕ → B), ∀ᶠ n in (U.val : Filter ℕ), ¬ P n (p n) (q n) := by
  have hb (n : ℕ) (hn : ¬ ∀ p q, P n p q) : ∃ p q, ¬ P n p q := by
    simpa only [not_forall] using hn
  choose! p q hp using hb
  exact ⟨p,q,(Ultrafilter.eventually_not.mpr h).mono hp⟩

theorem separated_limit {k l : ℕ} {p : ℕ → Fin k → Site} {q : ℕ → Fin l → Site}
    {A : Set (Point 2)} (hA : IsCompact A) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ᶠ n in (U.val : Filter ℕ),
      ∀ i ∈ List.ofFn (p n) ++ List.ofFn (q n), point n i ∈ A)
    (hs : ∀ᶠ n in (U.val : Filter ℕ), (List.ofFn (p n) ++ List.ofFn (q n)).Pairwise
      (fun i j => δ ≤ dist (point n i) (point n j))) :
    ∃ (x : Fin k → Point 2) (y : Fin l → Point 2), Function.Injective (Sum.elim x y) ∧
      Lift (U.val : Filter ℕ) id (fun n => Sum.elim (p n) (q n)) (Sum.elim x y) := by
  let X (n : ℕ) := point n ∘ Sum.elim (p n) (q n)
  have hc : IsCompact {v : Fin k ⊕ Fin l → Point 2 | ∀ i, v i ∈ A} :=
    isCompact_pi_infinite fun _ => hA
  have hx : {v : Fin k ⊕ Fin l → Point 2 | ∀ i, v i ∈ A} ∈ U.val.map X := by
    refine Ultrafilter.mem_map.mpr (hm.mono fun n hn => ?_)
    rintro (i|i)
    · exact hn _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · exact hn _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  obtain ⟨Y,_,hY⟩ := hc.ultrafilter_le_nhds' _ hx
  rw [Ultrafilter.coe_map] at hY
  have ht := tendsto_pi_nhds.mp (show Tendsto X (U.val : Filter ℕ) (𝓝 Y) from hY)
  have hi : Function.Injective Y := by
    intro i j he
    by_contra hn
    have hd : δ ≤ dist (Y i) (Y j) :=
      ge_of_tendsto ((ht i).dist (ht j)) (hs.mono fun _ h => Cloud.gap_sum h hn)
    rw [he,dist_self] at hd
    exact hδ.not_ge hd
  refine ⟨Y ∘ Sum.inl, Y ∘ Sum.inr, ?_⟩
  rw [show Sum.elim (Y ∘ Sum.inl) (Y ∘ Sum.inr) = Y by funext i; cases i <;> rfl]
  exact ⟨hi,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
