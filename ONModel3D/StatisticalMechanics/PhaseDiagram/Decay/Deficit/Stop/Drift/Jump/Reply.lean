module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Coefficient

/-! The homogeneous reply in degrees one through three is a single reading with
the posterior subtraction already included. See onset/jump.md (3), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory Table.Partition Table.Partition.Series

private theorem slope_small {d : ℕ} [NeZero d] (hd : d ≤ 3)
    {M : Series (Fin d) ℝ} (hM : M ∅ = 1) (ρ : ℝ) (Mr : Series (Fin d) ℝ) :
    slope ρ M Mr univ = corrected (fun B => #B ≤ 3) M Mr univ := by
  have h : Series.cut (fun B => #B ≤ 3) (loga M) = loga M := by
    ext B
    exact ite_eq_left ((card_le_univ B).trans ((Fintype.card_fin d).trans_le hd))
  have ht := expo_neg_mul (loga M)
  rw [expo_loga_unit hM] at ht
  have h' : expo (-loga M) * (const ρ * M) = (const ρ : Series (Fin d) ℝ) := by
    rw [mul_left_comm,ht,mul_one]
  rw [corrected,h,slope,mul_sub,h',Series.sub_apply]
  have hρ : (const ρ : Series (Fin d) ℝ) univ = 0 := by
    rw [← mul_one (const ρ : Series (Fin d) ℝ),const_mul_apply,Series.one_apply,
      ite_eq_right univ_nonempty.ne_empty,mul_zero]
  rw [hρ,sub_zero]

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K d : ℕ}
  {T : Walk μ K} {Q : V → Ω → ℝ} {F : Ω → ℝ} {k : Fin K} {ξ : Record K}

theorem atom_single [NeZero d] (hd : d ≤ 3) (hm : T.mass k.val ξ ≠ 0)
    (hQ : ∀ x, Walk.Tame μ (Q x)) (hF : Walk.Tame μ F) (x : Fin d → V) :
    Pair.atom d (T.responses Q k ξ F) x = T.single Q F k.val ξ ⟨d,x⟩ := by
  rw [T.atom_responses,Low.reply,← T.single_univ k.val ξ hQ hF ⟨d,x⟩]
  exact slope_small hd ((Walk.moments_empty _ _ _).trans (Walk.mean_one hm)) _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
