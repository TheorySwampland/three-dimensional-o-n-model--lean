module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Result

/-! The repeated adaptive scan pays the physical variance by the
decisions at each site and by the last pending predictions,
center/sequence.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate Moderate.Sweep PhaseDiagram Trial

variable {N : ℕ+} {a b c : Fin N} {β : ℝ}

theorem expense_bound (hβ : 0 < β) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R k : ℕ} {u s h : ℝ}, Pressure.Window β a b k u s h →
      ∀ P : Plan (DyadicTorus k) (R+1), P.Valid →
        h * level β a b k s h * spread β a b c k s h ≤
        C * level β a b k s h * Stage.expense hab (dyadicAction β a b k s h) P c h := by
  refine ⟨32 * Site.constant, mul_pos (by norm_num) Site.constant_pos, ?_⟩
  intro R k u s h w P hp
  obtain ⟨m, f, hf, h₀⟩ := exists_axes ⟨hac.symm, hbc.symm⟩
  let B : Account.Setup N k R m :=
    ⟨a, b, hab, β, u, s, h, hβ, w, P, hp, Equiv.ofBijective f hf⟩
  have he : B.c = c := congrArg Subtype.val h₀
  have hv := B.scale (Trial.variance B.valid_test B.valid_data B.estimate
    (square_bound B.valid_data) B.solve)
  rw [he] at hv
  exact hv

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
