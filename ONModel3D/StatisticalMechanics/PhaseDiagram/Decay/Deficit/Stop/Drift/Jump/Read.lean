module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Mass
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Read

/-! One observation of the low correction, charged to the norm of the current pair
block and the conditional second moment of its signal. See onset/jump.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype V] [DecidableEq V]
  {K m J d : ℕ} {site : Fin K → V} {j : Fin K} {I : Option (Set V)} {Λ : Scale V}
  {T : Walk μ K} {Q : V → Ω → ℝ} {F : Ω → ℝ} {ξ : Record K} {a e : ℝ}

omit [Fintype V] in
theorem group_present (M : Entry V → Entry V → ℝ) :
    groupMatrix (present site m J Λ j I) Report.table M =
      lift Report.final (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I) Report.table j M := by
  ext x y
  by_cases hx : j.val < Report.final x <;> by_cases hy : j.val < Report.final y <;>
    simp [groupMatrix,present,Schatten.lift,hx,hy]

theorem lowMass_response [NeZero d] (hd : d ≤ 3) (hL : 3 < Λ.L) (hJ : 3 ≤ J)
    (hm : T.mass j.val ξ ≠ 0) (hQ : ∀ x, Walk.Tame μ (Q x)) (hF : Walk.Tame μ F)
    (he : T.mean j.val ξ (fun ω => F ω^2) ≤ e^2)
    (ha : √(norm 4 (lift (n := Cell J K V) Report.final
      (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I) Report.table j (T.pairTable Q j.val ξ))) ≤ a) :
    lowMass site m j I (Pair.atom d (T.responses Q j ξ F)) ≤ (Λ.v^d * (3*e*a))^2 := by
  have h₁ := T.single_sq_le (present site m J Λ j I) Report.table hQ hF j.val ξ
  rw [group_present] at h₁
  have h₂ := h₁.trans (mul_le_mul he
    ((top_le_norm (by norm_num : (1:ℝ) ≤ 4) _).trans ((Real.sqrt_le_iff.mp ha).2))
    (top_nonneg _) (sq_nonneg _))
  have hf : (d.factorial:ℝ) ≤ 3^2 := by
    exact_mod_cast (Nat.factorial_le hd).trans (show Nat.factorial 3 ≤ 3^2 by decide)
  rw [show Pair.atom d (T.responses Q j ξ F) =
      fun x : Fin d → V => T.single Q F j.val ξ ⟨d,x⟩ from
        funext (Walk.atom_single hd hm hQ hF)]
  refine (lowMass_le (hd.trans_lt hL) (hd.trans hJ) _).trans ?_
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (sq_nonneg _)) (by positivity)).trans_eq ?_
  ring

theorem lowMass_reports [NeZero d] (hd : d ≤ 3) (hL : 3 < Λ.L) (hJ : 3 ≤ J)
    (hm : T.mass j.val ξ ≠ 0) (hQ : ∀ x, Walk.Tame μ (Q x))
    (ha : √(norm 4 (lift (n := Cell J K V) Report.final
      (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I) Report.table j (T.pairTable Q j.val ξ))) ≤ a) :
    lowMass site m j I (Pair.atom d (T.reports Q j ξ)) ≤ (Λ.v^d * (3*a))^2 := by
  have he : T.mean j.val ξ (fun ω => T.signal j ξ ω ^ 2) ≤ (1:ℝ)^2 := by
    rw [one_pow]
    exact Slice.mean_sq_one (T.tame_signal j ξ) (T.signal_le j ξ) hm
  simpa only [mul_one,Walk.reports] using lowMass_response hd hL hJ hm hQ (T.tame_signal j ξ) he ha

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
