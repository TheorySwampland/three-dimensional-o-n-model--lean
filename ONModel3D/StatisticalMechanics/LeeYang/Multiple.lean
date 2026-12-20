module

public import ONModel3D.StatisticalMechanics.LeeYang.Component
public import ONModel3D.StatisticalMechanics.LeeYang.Wave

/-! At a loss of strictness a multiple root occurs at a nonzero point,
off the unchanged coordinate plane, continuity/cone-heat.md, lines 51–58. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι : Type*} {d : ℕ} {P Q : MvPolynomial ι ℝ} {s : ι} {a b : ι → ℝ}

theorem multiple_of_not_strict (hb : P.HyperbolicAt b) (hn : ¬ Strict P b) :
    ∃ (a : ι → ℝ) (n : ℕ), a ≠ 0 ∧
      (affineLineRestriction a b P).rootMultiplicity 0 = n + 2 := by
  by_contra h
  apply hn
  refine ⟨hb, fun x hx => Multiset.nodup_iff_count_le_one.mpr fun r => ?_⟩
  rw [Polynomial.count_roots, ← multiplicity_shift]
  have ha : x + r • b ≠ 0 := by
    intro he
    exact hx (-r) (by rw [neg_smul, ← eq_neg_iff_add_eq_zero.mpr he])
  by_contra! hr
  exact h ⟨x + r • b, (affineLineRestriction (x + r • b) b P).rootMultiplicity 0 - 2,
    ha, by omega⟩

theorem multiple_off_plane (hp : P.IsHomogeneous d) (hs : Strict P b) (hb : b s = 0)
    (he : ∀ x : ι → ℝ, x s = 0 → eval x Q = eval x P) (ha : a ≠ 0)
    (hn : 2 ≤ (affineLineRestriction a b Q).rootMultiplicity 0) : a s ≠ 0 := by
  intro hz
  have hline : affineLineRestriction a b Q = affineLineRestriction a b P := by
    apply Polynomial.funext
    intro t
    rw [line_eval, line_eval]
    exact he _ (by simp [hz, hb])
  rw [hline] at hn
  have hroot := (Polynomial.rootMultiplicity_pos (line_ne_zero hp hs.1 a)).mp
    (lt_of_lt_of_le (by decide : 0 < 2) hn)
  rw [Polynomial.IsRoot, line_zero] at hroot
  have hsimple := hs.2 a (not_parallel_of_zero hp hs.1.1 ha hroot)
  have hcount := Multiset.nodup_iff_count_le_one.mp hsimple 0
  rw [Polynomial.count_roots] at hcount
  omega

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
