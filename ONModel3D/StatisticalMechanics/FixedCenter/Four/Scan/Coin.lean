module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Finish

/-! A coin can be averaged after the test at its own visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Finset Moderate

variable {T : Type} [Fintype T] [DecidableEq T] {R : ℕ} (P : Plan T R) (i : Slot T R)

def flip (ω : Tape T R) : Tape T R :=
  Function.update ω (stage i)
    (Function.update (ω (stage i)) (P.site i) (!P.bit ω i))

theorem bit_flip (ω : Tape T R) : P.bit (flip P i ω) i = !P.bit ω i := by
  simp [Plan.bit,flip]

theorem bit_flip_ne (ω : Tape T R) {j : Slot T R} (h : j ≠ i) :
    P.bit (flip P i ω) j = P.bit ω j := by
  unfold Plan.bit flip
  by_cases he : stage j = stage i
  · have hs : P.site j ≠ P.site i := fun h' => h (by
      rw [← P.atSite_site j, he, h', P.atSite_site])
    rw [he,Function.update_self,Function.update_of_ne hs]
  · rw [Function.update_of_ne he]

theorem flip_involutive : Function.Involutive (flip P i) := by
  intro ω
  funext j x
  suffices P.bit (flip P i (flip P i ω)) (P.atSite j x) = P.bit ω (P.atSite j x) by
    simpa only [Plan.bit,stage_atSite,Plan.site_atSite] using this
  by_cases he : P.atSite j x = i
  · rw [he,bit_flip,bit_flip,Bool.not_not]
  · rw [bit_flip_ne _ _ _ he,bit_flip_ne _ _ _ he]

omit [DecidableEq T] in
theorem pathMass_eq (ω : Tape T R) :
    pathMass P.p ω = ∏ j : Slot T R, if P.bit ω j then P.p (stage j) else 1 - P.p (stage j) := by
  rw [← Equiv.prod_comp P.slots, Fintype.prod_prod_type]
  simp [pathMass, coin, Plan.slots, Plan.bit]

theorem sum_pathMass_of_flip (g : Tape T R → ℝ) (hg : ∀ ω, g (flip P i ω) = g ω) :
    ∑ ω, pathMass P.p ω * (if P.bit ω i then g ω else 0) =
      P.p (stage i) * ∑ ω, pathMass P.p ω * g ω := by
  let f (ω : Tape T R) := pathMass P.p ω *
    ((if P.bit ω i then g ω else 0) - P.p (stage i) * g ω)
  have h (ω) : f (flip P i ω) = -f ω := by
    let Q (ω : Tape T R) (k : Slot T R) := if P.bit ω k then P.p (stage k) else 1 - P.p (stage k)
    have hu : ∏ k ∈ univ.erase i, Q (flip P i ω) k = ∏ k ∈ univ.erase i, Q ω k :=
      prod_congr rfl fun k hk => by simp only [Q,bit_flip_ne _ _ _ (ne_of_mem_erase hk)]
    have hp (τ) : pathMass P.p τ = Q τ i * ∏ k ∈ univ.erase i, Q τ k :=
      (pathMass_eq P τ).trans (mul_prod_erase univ (Q τ) (mem_univ i)).symm
    unfold f
    rw [hg,hp,hp,hu]
    simp only [Q,bit_flip]
    cases P.bit ω i <;> simp <;> ring
  have ht := Equiv.sum_comp (flip_involutive P i).toPerm f
  change ∑ ω, f (flip P i ω) = ∑ ω, f ω at ht
  simp only [h, sum_neg_distrib] at ht
  have hz : ∑ ω, f ω = 0 := by linarith
  rw [← sub_eq_zero, mul_sum, ← sum_sub_distrib]
  refine Eq.trans ?_ hz
  exact sum_congr rfl fun ω _ => by unfold f; ring

theorem sum_pathMass_bit (g : Tape T R → ℝ)
    (hg : ∀ ω ω', (∀ j < i, P.bit ω j = P.bit ω' j) → g ω' = g ω) :
    ∑ ω, pathMass P.p ω * (if P.bit ω i then g ω else 0) =
      P.p (stage i) * ∑ ω, pathMass P.p ω * g ω :=
  sum_pathMass_of_flip P i g fun ω => hg ω _ fun _ hj => (bit_flip_ne P i ω hj.ne).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
