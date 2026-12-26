module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Segment

/-! Raising the noise of a stopped column. The same calculation works for a marked column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}

namespace Column

variable (B : Column S V)

/-- The square function of the part including a shift or a low insertion. -/
def lowPart (c : Cell J K V → ℝ) (ξ : Record K) :=
  ∑ k, ‖Report.shift Report.final c Report.table B.residual k ξ‖ ^ 2

omit [DecidableEq V] in
theorem final_sq (c : Cell J K V → ℝ) (ξ : Record K) :
    ‖B.path c K ξ‖ ^ 2 =
      ∑ a, (c a * B.read a.2.2.val ξ (Report.table a)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun a _ => ?_
  change ‖c a * B.read (min K a.2.2.val) ξ (Report.table a)‖ ^ 2 = _
  rw [min_eq_right (Nat.le_of_lt_succ a.2.2.isLt),Real.norm_eq_abs,sq_abs]

/-- The rising part pays the square of the final column, with a small coefficient.
The cost of the fixed terminal pieces is their square function. -/
theorem rise (P : Panel B.site m J Λ ι)
    (hm : ∀ x, count B.site x K ≤ m) (hJ : J ≤ 2*m) (hτ : 0 ≤ τ)
    (hγ : ∀ k ξ, B.γ k ξ ^ 2 ≤ τ/m) (I : Option (Set V)) (ξ : Record K) :
    let c := weight B.site m J Λ I
    (∑ k, ‖B.noise c k ξ‖ ^ 2) ≤
      9/2 * (16 * Real.exp 1 * (4*τ) * Λ.v^2) * ‖B.path c K ξ‖ ^ 2 +
        9/2 * B.lowPart c ξ +
        (4 * P.pieces (B.noise c) ξ + ∑ k ∈ P.edge, ‖B.noise c k ξ‖ ^ 2) := by
  intro c
  have h := Report.ascend (A := Λ.A) (T := Λ.T) Λ.one_le Λ.height Λ.v_pos hm hJ
    (show 0 ≤ 4*τ by positivity)
    (γ := fun k => B.gainAt k ξ) (fun k => B.gainAt_le hτ k ξ (hγ k ξ)) I
    (b := fun k => B.read k ξ) (fun k => B.read_perm k ξ)
    (h := fun k => B.glow k ξ) (x := fun k => B.residual k ξ) (fun k => B.glow_eq k ξ)
    (ε := fun k => S.chance.noise k.val ξ)
    (fun k => S.chance.is_noise.upper k.val k.isLt ξ)
    P.lower P.upper P.support (fun k a ha hw _ => P.covered I k a ha hw)
  refine le_trans ?_ (add_le_add le_rfl (P.recover_all I B.shock ξ))
  rw [B.final_sq]
  simp only [noise,lowPart,Report.norm_shift]
  exact h

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
