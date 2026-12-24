module

public import ONModel3D.StatisticalMechanics.ExternalField.Statement
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Insert
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Sum
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Translate
import ONModel3D.StatisticalMechanics.PhaseDiagram.Pressure

/-! The gain of a fixed window converges along all finite regions.
Every region is reached from a cube by inserting single sites, and the
changes are summable in the distance from the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter Limit
open scoped Topology

variable {N : ℕ+} {β h : ℝ}

/-- Insertion of finitely many sites outside a region containing the window. -/
private theorem gain_union_le {e : Fin N} {S : Finset Site} {z l : Profile N} {g : Site → ℝ}
    (hg : ∀ Λ : Finset Site, S ⊆ Λ → ∀ p ∉ Λ,
      |gain β e h (insert p Λ) z l - gain β e h Λ z l| ≤ g p)
    {Λ : Finset Site} (hS : S ⊆ Λ) (T : Finset Site) (hT : Disjoint T Λ) :
    |gain β e h (T ∪ Λ) z l - gain β e h Λ z l| ≤ ∑ p ∈ T, g p := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.disjoint_insert_left] at hT
    have h1 := hg (T ∪ Λ) (hS.trans Finset.subset_union_right) p fun hm =>
      (Finset.mem_union.mp hm).elim hp hT.1
    rw [Finset.insert_union, Finset.sum_insert hp]
    refine (abs_sub_le _ (gain β e h (T ∪ Λ) z l) _).trans (add_le_add h1 (ih hT.2))

theorem hasLimitGain (hβ : 0 < β) (hm : HasMixedDecay N β) (hh : 0 < h) :
    HasLimitGain N β h := by
  intro a e hae r hr hrh S z l hw
  obtain ⟨c, C, hc, hC, hb⟩ := hm (h/2) (half_pos hh)
  let L := ∑ y ∈ S, length y
  let K := insertConstant N β r c C S * Real.exp (c/8 * L)
  let g (p : Site) := K * Real.exp (-(c/8 * length p))
  have hK : 0 ≤ insertConstant N β r c C S := by
    unfold insertConstant
    positivity
  have hg0 (p : Site) : 0 ≤ g p := by positivity
  have hg (Λ : Finset Site) (hS : S ⊆ Λ) (p : Site) (hp : p ∉ Λ) :
      |gain β e h (insert p Λ) z l - gain β e h Λ z l| ≤ g p := by
    refine (insert_bound (D := max 0 (length p - L)) hβ.le hh.le hb hC.le hc.le hae hr hrh hw hp
      (fun hs => hp (hS hs)) (le_max_left _ _) fun y hy => ?_).trans ?_
    · refine max_le (length_nonneg _) (le_trans ?_ (length_sub_le p y))
      exact sub_le_sub_left (Finset.single_le_sum (fun x _ => length_nonneg x) hy) _
    · unfold g K
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
      have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (length p - L))
        (by positivity : 0 ≤ c/8)
      linarith only [h1]
  have hs : Summable g := (summable_exp_length (by positivity : 0 < c/8)).mul_left K
  have hbox : Monotone box := monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ
  have hu (ε : ℝ) (hε : 0 < ε) : ∃ R : ℕ, ∀ Λ : Finset Site, box R ⊆ Λ →
      |gain β e h Λ z l - gain β e h (box R) z l| ≤ ε := by
    obtain ⟨T, hT⟩ := summable_iff_vanishing_norm.mp hs ε hε
    obtain ⟨R, hR⟩ := (eventually_subset_box (S ∪ T)).exists
    refine ⟨R, fun Λ hΛ => ?_⟩
    have h1 := gain_union_le hg (Finset.subset_union_left.trans hR) (Λ \ box R)
      Finset.sdiff_disjoint
    rw [Finset.sdiff_union_of_subset hΛ] at h1
    refine h1.trans ((le_abs_self _).trans (hT _ ?_).le)
    exact Finset.sdiff_disjoint.mono_right (Finset.subset_union_right.trans hR)
  have hcs : CauchySeq fun n => gain β e h (box n) z l := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨R, hR⟩ := hu (ε/2) (half_pos hε)
    exact ⟨R, fun n hn => (hR _ (hbox hn)).trans_lt (half_lt_self hε)⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨p, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hu (ε/2) (half_pos hε)
  have hl : |p - gain β e h (box R) z l| ≤ ε/2 :=
    le_of_tendsto ((hp.sub_const _).abs) ((eventually_ge_atTop R).mono fun n hn => hR _ (hbox hn))
  refine ⟨R, fun Λ x hx => ?_⟩
  have h1 : box R ⊆ move (-x) Λ := by
    intro y hy
    have h2 := hx ((mem_move x y).mpr hy)
    rwa [← move_neg x Λ, mem_move] at h2
  rw [← move_neg x Λ, gain_move]
  refine (abs_sub_le _ (gain β e h (box R) z l) _).trans ?_
  rw [abs_sub_comm _ p]
  exact (add_le_add (hR _ h1) hl).trans_eq (add_halves ε)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
