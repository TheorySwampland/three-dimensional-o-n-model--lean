module

public import ONModel3D.StatisticalMechanics.Susceptibility.Chess.Double

/-! Chessboard amplification in tile (3) on the dyadic tori. Double once
in each of the three coordinate directions per round. At each reflection
the current width in the selected direction is at most half the period. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess

open MeasureTheory PhaseDiagram

section Round

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {k R m n r : ℕ}

theorem Attained.cube {P : Board.Piece k R} (ha : Attained β i j P (fun _ => n) m)
    (hβ : 0 ≤ β) (hn : n ≤ 2^(k+1)) :
    Attained β i j P (fun _ => 2*n) (8*m) := by
  have ha₁ := ha.double hβ 0 hn
  have ha₂ := ha₁.double hβ 1 (by simpa [twice] using hn)
  have ha₃ := ha₂.double hβ 2 (by simpa [twice] using hn)
  have hw : twice (twice (twice (fun _ => n) 0) 1) 2 = fun _ => 2*n := by
    funext d
    fin_cases d <;> simp [twice]
  have hm : m+m + (m+m) + (m+m + (m+m)) = 8*m := by omega
  rwa [hw, hm] at ha₃

theorem rounds (hβ : 0 ≤ β) (i j : Fin N) (P : Board.Piece k (2^r)) (hin : Board.Inside P)
    (u : ℕ) (hu : r+u ≤ k) :
    Attained β i j P (fun _ => 2^(r+u+2)) (8^u) := by
  induction u with
  | zero =>
    have hpow : (2 : ℕ)^(r+0+2) = 4*2^r := by rw [Nat.add_zero, pow_add]; ring
    rw [hpow, pow_zero]
    exact initial β i j P hin
  | succ u ih =>
    have hn : (2 : ℕ)^(r+u+2) ≤ 2^(k+1) := pow_le_pow_right₀ (by decide) (by omega)
    rw [show r+u.succ+2 = r+u+2+1 by omega, pow_succ' 2 (r+u+2), pow_succ' 8 u]
    exact (ih (by omega)).cube hβ hn

end Round

/-- Fill all dyadic cells with disjoint translates and reflected copies of
the initial piece. The two spins marking a piece move along with it. -/
theorem fill {N : ℕ+} {β : ℝ} {i j : Fin N} (hβ : 0 ≤ β) (_hij : i ≠ j)
    {r k : ℕ} (h : r ≤ k) (P : Board.Piece k (2^r)) (hin : Board.Inside P) :
    ∃ F : Fin ((2^(k-r))^3) → Board.Piece k (2^r),
      (∀ x y, x ≠ y → Disjoint (F x).sites (F y).sites) ∧
      (Board.average β i j P)^((2^(k-r))^3) ≤
        ∫ σ, ∏ x, Board.value β i j (F x) σ ∂(torusLaw N β (dyadicProjection k)).toMeasure := by
  have ha := rounds hβ i j P hin (k-r) (by omega)
  have he : (8 : ℕ)^(k-r) = (2^(k-r))^3 := by
    rw [show (8 : ℕ) = 2^3 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
  rw [he] at ha
  obtain ⟨F, hs, _, hl⟩ := ha
  exact ⟨F, hs, hl⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess
