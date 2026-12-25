module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Full
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! One more mark on a cycle: the sum over all cycles grows by the sum of the inverse distances
to the other marks, lemma six of decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle (wheels mem_wheels
  movers mem_movers mover_mem sum_movers cycle_swap cycle_alone)

namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset

variable {V X : Type} [Fintype V] [DecidableEq V] {S : Finset V} {k : V} {w : X → X → ℝ}

/-- The sum over the cycles through the marks in `S`. -/
def ring (w : X → X → ℝ) (z : V → X) (S : Finset V) : ℝ :=
  ∑ σ ∈ wheels S, ∏ v ∈ S, w (z v) (z (σ v))

omit [Fintype V] [DecidableEq V] in
theorem apply_back (τ : Equiv.Perm V) (l : V) : τ (τ⁻¹ l) = l := τ.apply_symm_apply l

theorem sum_wheels {R : Type*} [AddCommMonoid R] (hk : k ∉ S) (hS : S.Nonempty)
    (f : Equiv.Perm V → R) : ∑ σ ∈ wheels (insert k S), f σ =
      ∑ l ∈ S, ∑ τ ∈ wheels S, f (Equiv.swap k l * τ) := by
  classical
  have h1 : ∑ σ ∈ wheels (insert k S), f σ = ∑ l ∈ insert k S, ∑ τ ∈ movers S,
      if (Equiv.swap k l * τ).IsCycleOn (insert k S : Finset V) then f (Equiv.swap k l * τ) else 0 := by
    rw [wheels, sum_filter, sum_movers hk]
  have h2 : ∑ τ ∈ movers S, (if (Equiv.swap k k * τ).IsCycleOn (insert k S : Finset V)
      then f (Equiv.swap k k * τ) else 0) = 0 := by
    refine sum_eq_zero fun τ hτ => ite_eq_right fun h' => hS.ne_empty ?_
    rw [Equiv.swap_self] at h'
    exact (cycle_alone hk hτ).mp h'
  rw [h1, sum_insert hk, h2, zero_add]
  refine sum_congr rfl fun l hl => ?_
  rw [wheels, sum_filter]
  refine sum_congr rfl fun τ hτ => ?_
  congr 1
  exact propext (cycle_swap hk hl hτ)

/-- The insertion of one mark into one edge. -/
theorem prod_swap_le (hw : ∀ x y, 0 ≤ w x y)
    (ht : ∀ x y y', x ≠ y → y ≠ y' → x ≠ y' → w x y * w y y' ≤ w x y' * (w x y + w y y'))
    {z : V → X} (hz : Set.InjOn z (insert k S : Finset V)) (hk : k ∉ S) (hS : S.Nontrivial) {l : V}
    (hl : l ∈ S) {τ : Equiv.Perm V} (hτ : τ ∈ wheels S) :
    ∏ v ∈ insert k S, w (z v) (z ((Equiv.swap k l * τ) v)) ≤
      (∏ v ∈ S, w (z v) (z (τ v))) * (w (z (τ⁻¹ l)) (z k) + w (z k) (z l)) := by
  obtain ⟨hm, hc⟩ := mem_wheels.mp hτ
  have hτk : τ k = k := mem_movers.mp hm k hk
  have hu : τ⁻¹ l ∈ S := by
    by_contra hn
    have h1 := mem_movers.mp hm _ hn
    rw [apply_back] at h1
    exact hn (h1 ▸ hl)
  set u := τ⁻¹ l with hud
  have hul : τ u = l := apply_back τ l
  have hne : u ≠ l := fun h => hc.apply_ne hS hl (by rw [← h, hul, h])
  have hkl : k ≠ l := fun h => hk (h ▸ hl)
  have hku : k ≠ u := fun h => hk (h ▸ hu)
  have h1 : (Equiv.swap k l * τ) k = l := by
    rw [Equiv.Perm.mul_apply, hτk, Equiv.swap_apply_left]
  have h2 : (Equiv.swap k l * τ) u = k := by
    rw [Equiv.Perm.mul_apply, hul, Equiv.swap_apply_right]
  have h3 : ∀ v ∈ S.erase u, (Equiv.swap k l * τ) v = τ v := fun v hv => by
    obtain ⟨hv, hvS⟩ := mem_erase.mp hv
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · intro h
      exact hk (h ▸ mover_mem hm hvS)
    · intro h
      exact hv (τ.injective (h.trans hul.symm))
  rw [prod_insert hk, h1, ← mul_prod_erase S _ hu, h2,
    prod_congr rfl fun v hv => by rw [h3 v hv], ← mul_prod_erase S (fun v => w (z v) (z (τ v))) hu, hul]
  have hin {a b : V} (ha : a ∈ insert k S) (hb : b ∈ insert k S) (hab : a ≠ b) : z a ≠ z b :=
    fun h => hab (hz ha hb h)
  have h4 := ht (z u) (z k) (z l) (hin (mem_insert_of_mem hu) (mem_insert_self _ _) hku.symm)
    (hin (mem_insert_self _ _) (mem_insert_of_mem hl) hkl)
    (hin (mem_insert_of_mem hu) (mem_insert_of_mem hl) hne)
  have h5 : 0 ≤ ∏ v ∈ S.erase u, w (z v) (z (τ v)) := prod_nonneg fun _ _ => hw _ _
  calc _ = w (z u) (z k) * w (z k) (z l) * ∏ v ∈ S.erase u, w (z v) (z (τ v)) := by ring
    _ ≤ w (z u) (z l) * (w (z u) (z k) + w (z k) (z l)) * ∏ v ∈ S.erase u, w (z v) (z (τ v)) :=
      mul_le_mul_of_nonneg_right h4 h5
    _ = _ := by ring

theorem ring_nonneg (hw : ∀ x y, 0 ≤ w x y) (z : V → X) (S : Finset V) : 0 ≤ ring w z S :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _

/-- One more mark. -/
theorem ring_insert (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (ht : ∀ x y y', x ≠ y → y ≠ y' → x ≠ y' → w x y * w y y' ≤ w x y' * (w x y + w y y'))
    {z : V → X} (hz : Set.InjOn z (insert k S : Finset V)) (hk : k ∉ S) (hS : S.Nontrivial) :
    ring w z (insert k S) ≤ ring w z S * (2 * ∑ l ∈ S, w (z l) (z k)) := by
  rw [ring, sum_wheels hk hS.nonempty, sum_comm, ring, sum_mul]
  refine sum_le_sum fun τ hτ => ?_
  refine (sum_le_sum fun l hl => prod_swap_le hw ht hz hk hS hl hτ).trans_eq ?_
  obtain ⟨hm, hc⟩ := mem_wheels.mp hτ
  rw [← mul_sum, sum_add_distrib, two_mul]
  congr 2
  · refine sum_nbij' (fun l => τ⁻¹ l) (fun l => τ l) (fun l hl => ?_) (fun l hl => mover_mem hm hl)
      (fun l _ => by simp) (fun l _ => by simp) fun l _ => rfl
    by_contra hn
    have h1 := mem_movers.mp hm _ hn
    rw [apply_back] at h1
    exact hn (h1 ▸ hl)
  · exact sum_congr rfl fun l _ => hs _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
