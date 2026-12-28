module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exponential moments by exposing one cluster at a time

Each small patch is used until no cluster from it reaches the target.
One successful exposure costs a factor `T`; failures remove vertices
without changing the crossing count. A first-success term keeps the
bound independent of the number of potential starting sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

namespace Stage

variable {A U D B C : Finset Site} {x : Site} {m : Stage}
    {p : BondState A → ℝ} {H : Finset (BondState A)} {T M : ℝ}

def Small (m : Stage) (p : BondState A → ℝ) (T : ℝ) (D : Finset Site) : Prop :=
  ∀ U H, m.Valid U H →
    2 * T * (∑ ω ∈ H, if m.hit U D ω then p ω else 0) ≤ ∑ ω ∈ H, p ω

def Moment (m : Stage) (p : BondState A → ℝ) (T : ℝ) (D : Finset Site) (M : ℝ) : Prop :=
  ∀ U H, m.Valid U H →
    (∑ ω ∈ H, T ^ (m.arms U D ω).card * p ω) ≤ M * ∑ ω ∈ H, p ω

private def cost (m : Stage) (U D : Finset Site) (M T : ℝ) (p : BondState A → ℝ) (ω : BondState A) :=
  M * p ω + 2 * M * T * (if m.hit U D ω then p ω else 0)

private def control (m : Stage) (U D B : Finset Site) (M T : ℝ) (p : BondState A → ℝ)
    (H : Finset (BondState A)) :=
  (∑ ω ∈ H, T ^ (m.arms U (D ∪ B) ω).card * p ω) ≤ ∑ ω ∈ H, cost m U D M T p ω

private theorem coarse (hd : m.Small p T D) (hM : 0 ≤ M) (h : m.Valid U H)
    (hc : control m U D B M T p H) :
    (∑ ω ∈ H, T ^ (m.arms U (D ∪ B) ω).card * p ω) ≤ 2 * M * ∑ ω ∈ H, p ω := by
  refine le_trans hc ?_
  simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (hd U H h) hM]

private theorem miss (hp : 0 ≤ p) (hT : 1 ≤ T) (hM : 0 ≤ M)
    (hb : m.Moment p T B M) (h : m.Valid U H) (he : ¬(U ∩ D).Nonempty) :
    control m U D B M T p H := by
  have hu (ω : BondState A) : m.arms U (D ∪ B) ω = m.arms U B ω := by
    rw [arms_union, arms, Finset.not_nonempty_iff_eq_empty.mp he]
    simp
  unfold control
  simp only [hu]
  refine (hb U H h).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => le_add_of_nonneg_right ?_
  exact mul_nonneg (by positivity) (ite_nonneg (hp ω) le_rfl)

private theorem inspect_control (hp : 0 ≤ p) (hT : 1 ≤ T) (hM : 0 ≤ M)
    (hd : m.Small p T D) (hx : x ∈ U) (hx' : x ∈ D)
    (h : m.Valid U H) (ih : control m (U \ C) D B M T p (m.fiber U H x C)) :
    control m U D B M T p (m.fiber U H x C) := by
  let W := m.fiber U H x C
  have hu : m.Valid (U \ C) W := h.inspect hx C
  have h₁ (ω : BondState A) (hω : ω ∈ W) :
      m.component U ω x = C := (Finset.mem_filter.mp hω).2
  have h₂ (ω : BondState A) (hω : ω ∈ W) :
      m.reaches ω x ↔ (C ∩ m.F).Nonempty := by
    rw [← h₁ ω hω]
    exact reaches_iff (h.sealed _ (Finset.mem_filter.mp hω).1) hx
  by_cases he : (C ∩ m.F).Nonempty
  · have hl (ω : BondState A) (hω : ω ∈ W) :
        (m.arms U (D ∪ B) ω).card ≤ (m.arms (U \ C) (D ∪ B) ω).card + 1 := by
      rw [← h₁ ω hω]
      exact (Finset.card_le_card (arms_erase m _ _ _ x)).trans (Finset.card_insert_le _ _)
    unfold control
    calc
      _ ≤ T * ∑ ω ∈ W, T ^ (m.arms (U \ C) (D ∪ B) ω).card * p ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ω hω => ?_
        rw [← mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (hl _ hω)) (hp ω)
      _ ≤ T * (2 * M * ∑ ω ∈ W, p ω) :=
        mul_le_mul_of_nonneg_left (coarse hd hM hu ih) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_le_sum fun ω hω => ?_
        rw [cost, ite_eq_left (arms_first hx hx' ((h₂ _ hω).mpr he)), mul_comm T]
        exact le_add_of_nonneg_left (mul_nonneg hM (hp ω))
  · unfold control at ih ⊢
    have he' (ω : BondState A) (hω : ω ∈ W) (S : Finset Site) :
        m.arms U S ω = m.arms (U \ C) S ω := by
      rw [← h₁ ω hω]
      exact arms_erase_miss (mt (h₂ _ hω).mp he)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω hω => ?_)) (ih.trans_eq ?_)
    · rw [he' _ hω]
    · refine Finset.sum_congr rfl fun ω hω => ?_
      have hhit : m.hit U D ω ↔ m.hit (U \ C) D ω := by rw [hit, hit, he' _ hω]
      simp only [cost, hhit]

private theorem explore (hp : 0 ≤ p) (hT : 1 ≤ T) (hM : 0 ≤ M)
    (hd : m.Small p T D) (hb : m.Moment p T B M) (h : m.Valid U H) :
    control m U D B M T p H := by
  induction U using Finset.strongInductionOn generalizing H with
  | _ U ih =>
    by_cases hv : (U ∩ D).Nonempty
    · obtain ⟨x, hx⟩ := hv
      obtain ⟨hu, hd'⟩ := Finset.mem_inter.mp hx
      have hm (ω : BondState A) (hω : ω ∈ H) :
          m.component U ω x ∈ H.image (fun τ => m.component U τ x) :=
        Finset.mem_image_of_mem _ hω
      unfold control
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω => m.component U ω x) hm,
        ← Finset.sum_fiberwise_of_maps_to (g := fun ω => m.component U ω x) hm]
      refine Finset.sum_le_sum fun C hC => inspect_control hp hT hM hd hu hd' h ?_
      apply ih _ _ (h.inspect hu C)
      obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨Finset.sdiff_subset, fun he => (card_residual hu m ω).not_ge (Finset.card_le_card he)⟩
    · exact miss hp hT hM hb h hv

theorem Moment.extend (hp : 0 ≤ p) (hT : 1 ≤ T) (hM : 0 ≤ M)
    (hd : m.Small p T D) (hb : m.Moment p T B M) :
    m.Moment p T (D ∪ B) (2 * M) :=
  fun _ _ h => coarse hd hM h (explore hp hT hM hd hb h)

theorem Moment.cover {ι : Type} (hp : 0 ≤ p) (hT : 1 ≤ T)
    (J : Finset ι) (D : ι → Finset Site) (hd : ∀ i ∈ J, m.Small p T (D i)) :
    m.Moment p T (J.biUnion D) (2 ^ J.card) := by
  induction J using Finset.induction_on with
  | empty =>
    intro U H _
    simp [arms]
  | @insert i J hi ih =>
    rw [Finset.forall_mem_insert] at hd
    have he : (insert i J).biUnion D = D i ∪ J.biUnion D := by
      ext x
      simp
    rw [he, Finset.card_insert_of_notMem hi, pow_succ']
    exact Moment.extend hp hT (by positivity) hd.1 (ih hd.2)

theorem Moment.le (hp : 0 ≤ p) (hT : 1 ≤ T) (h : m.Moment p T D M)
    (hb : B ⊆ D) {N : ℝ} (hn : M ≤ N) : m.Moment p T B N := by
  intro U H hH
  refine le_trans ?_ ((h _ _ hH).trans
    (mul_le_mul_of_nonneg_right hn (Finset.sum_nonneg fun ω _ => hp ω)))
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hT (Finset.card_le_card ?_)) (hp ω)
  exact Finset.image_mono _ (Finset.filter_subset_filter _ (Finset.inter_subset_inter
    (Finset.Subset.refl _) hb))

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
