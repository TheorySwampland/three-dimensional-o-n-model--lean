module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Tail
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Label

/-! Discrete Fourier coefficients select momenta modulo the transverse
width. The extra terms have frequency at least π times that width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Filter Real Copy

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {p : Option Momentum}

def MatchesResidue (L : ℕ+) (p : Option Momentum) (a : Occupation) : Prop :=
  ∀ k, p = some k → reduce L (totalMomentum a) = reduce L k

def periodic (L : ℕ+) (R : Action N d) (p : Option Momentum) (r : ℕ) :=
  ∑' a : {a : Occupation // MatchesResidue L p a}, term R r a.val

theorem residue_of_eq (L : ℕ+) {a : Occupation} (h : MatchesMomentum p a) :
    MatchesResidue L p a := fun k hk => congrArg (reduce L) (h k hk)

theorem low_residue {a : Occupation} (hp : Admissible L p) (ha : frequency a < π * L.val) :
    MatchesResidue L p a ↔ MatchesMomentum p a := by
  refine ⟨fun h k hk => ?_, residue_of_eq L⟩
  subst p
  exact (reduce_inj (admissible ha) hp).mp (h k rfl)

theorem alias_le (hR : IsType R) (hp : Admissible L p) (hr : 0 < r) :
    |periodic L R p r - heat R p r| ≤ tail N (π * L.val) := by
  let S := {a : Occupation | MatchesResidue L p a}
  let T := {a : Occupation | MatchesMomentum p a}
  have hs := term_summable hR hr
  change |(∑' a : S, term R r a.val) - (∑' a : T, term R r a.val)| ≤ _
  rw [tsum_subtype S (term R r), tsum_subtype T (term R r),
    ← (hs.indicator S).tsum_sub (hs.indicator T), ← Real.norm_eq_abs]
  refine tsum_tail (fun a => ?_) (fun a ha => ?_)
  · simp only [Set.indicator, Real.norm_eq_abs]
    split_ifs <;> simp [term_le hR hr, abs_of_nonneg (term_nonneg R r a), majorant_nonneg]
  · have he : a ∈ S ↔ a ∈ T := low_residue hp ha
    by_cases hx : a ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (he.mp hx), sub_self]
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt he.mpr hx), sub_self]

theorem uniform_alias (N : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ (d : ℕ+) (R : Action N d), IsType R →
      ∀ p, Admissible L p → ∀ (r : ℕ), 0 < r → |periodic L R p r - heat R p r| < ε := by
  filter_upwards [(alias_zero N).eventually (gt_mem_nhds hε)] with L hL
  exact fun _ _ hR _ hp _ hr => (alias_le hR hp hr).trans_lt hL

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
