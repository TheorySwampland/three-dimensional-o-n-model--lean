module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Result

/-! Two orthogonal planes merge for at least four spin components. Twice the
stiffness at a transverse frequency is at most the rate of one plane at a
larger rotation, up to the squared quotient of the two scales,
continuity/smooth-charge.md, equation (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge

open FixedCenter.Large FixedCenter.Large.Charge Filter

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- The comparison with its explicit constant, which does not depend on the
number of spin components. It holds at every inverse temperature. -/
theorem two_stiffness_le (hN : 4 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j) {M q : ℕ} [NeZero M]
    {η ε ε' : ℝ} (hq : 1 ≤ q) (hM : 2 * q ∣ M) (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1/4) (hε' : 0 < ε') : ∀ᶠ m in atTop,
      2 * stiffness β i j (side m) M q ≤
        (1 + ε) * rate β i j M η + mergeConstant 2 β / (ε^2 * (q * η)^2) + ε' := by
  exact_mod_cast stiffness_pairs_le (r := 2) dvd_rfl two_pos hN hβ hij hq hM hη hη1 hε hε1 hε'

/-- The comparison in the form of `ChargeBound` with the factor two. -/
theorem exists_two_stiffness_le (hN : 4 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j) :
    ∃ C : ℝ, ∀ (M : ℕ) [NeZero M] (q : ℕ) (η ε : ℝ), 1 ≤ q → 2 * q ∣ M → 0 < η → η ≤ 1 →
      0 < ε → ε ≤ 1/4 → ∀ ε' : ℝ, 0 < ε' → ∀ᶠ m in atTop,
        2 * stiffness β i j (side m) M q ≤
          (1 + ε) * rate β i j M η + C / (ε^2 * (q * η)^2) + ε' :=
  ⟨mergeConstant 2 β, fun _ _ _ _ _ hq hM hη hη1 hε hε1 _ hε' =>
    two_stiffness_le hN hβ hij hq hM hη hη1 hε hε1 hε'⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge
end
