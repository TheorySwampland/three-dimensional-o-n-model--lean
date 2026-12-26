module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Bound
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Below an energy cutoff all occupied modes lie in a finite box,
and the occupations lie in a finite interval of finitely supported
functions. In particular every frequency is isolated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

theorem finite_mode (B : ℝ) : Set.Finite {k : Mode | length k ≤ B} := by
  obtain ⟨n,hn⟩ := exists_nat_gt B
  refine Set.Finite.of_injOn (f := fun k : Mode => k.val) ?_ Subtype.val_injective.injOn
    (Set.finite_Icc (fun _ => -(n:ℤ)) (fun _ => (n:ℤ)))
  intro k hk
  have hh (i : Fin 2) : |k.val i| ≤ (n:ℤ) := by
    exact_mod_cast (abs_coord_le k i).trans (le_trans hk hn.le)
  exact ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩

theorem finite_le (B : ℝ) : Set.Finite {a : Occupation | frequency a ≤ B} := by
  classical
  let D := B/(2*π)
  obtain ⟨n,hn⟩ := exists_nat_gt D
  let s := (finite_mode D).toFinset
  let z : Occupation := ∑ k ∈ s, Finsupp.single k n
  refine (Set.finite_Icc (0:Occupation) z).subset ?_
  intro a ha
  have hl {x : ℝ} (h : 2*π*x ≤ frequency a) : x ≤ D := by
    unfold D
    rw [le_div_iff₀ (by positivity : 0 < 2*π), mul_comm]
    exact h.trans ha
  have hc : charge a ≤ n := by exact_mod_cast (hl (charge_le a)).trans hn.le
  refine ⟨zero_le,fun k => ?_⟩
  by_cases hk : k ∈ a.support
  · have hm : k ∈ s := (finite_mode D).mem_toFinset.mpr (hl (mode_le hk))
    have hz : Finsupp.single k n ≤ z :=
      single_le_sum_of_canonicallyOrdered (f := fun j => Finsupp.single j n) hm
    refine ((count_le_charge k a).trans hc).trans ?_
    simpa only [Finsupp.single_eq_same] using hz k
  rw [Finsupp.notMem_support_iff.mp hk]
  exact Nat.zero_le _

theorem isolated (x : ℝ) : ∃ ε > 0, ∀ a, frequency a ≠ x → ε ≤ |frequency a - x| := by
  let s := frequency '' {a : Occupation | frequency a ≤ x+1} \ {x}
  have hs : s.Finite := ((finite_le (x+1)).image frequency).sdiff
  have hx : x ∈ sᶜ := fun h => h.2 rfl
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl x hx
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun a ha => ?_⟩
  by_contra! h
  have hb : frequency a ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact h.trans_le (min_le_left _ _)
  apply he hb
  exact ⟨⟨a,by change frequency a ≤ x+1; linarith only [(le_abs_self _).trans_lt (h.trans_le (min_le_right _ _))],rfl⟩,ha⟩

theorem separated {x : ℝ} (hx : x ∉ Set.range frequency) :
    ∃ ε > 0, ∀ a, ε ≤ |frequency a - x| := by
  obtain ⟨ε,hε,he⟩ := isolated x
  exact ⟨ε,hε,fun a => he a (fun h => hx ⟨a,h⟩)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
