module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Target.Fee

/-! The conditional replacement estimate at fixed exterior data, in the
form required for the prism. The coefficient is uniform in the network,
the amplified shift, the transport plan and the width of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target

open MeasureTheory

theorem bound {N : ℕ+} {D CL : ℝ} (A : Exchange.Cost N D) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (P : Outer.Table N V E) {d : V → ℝ} {t b h Y : ℝ}
      {π : Measure ((V → ℝ) × (V → ℝ))} {l : ℕ} {Z : ℝ},
      Passage.Ready P.u P.v P.J P.s d D t b h Y π →
      (∀ e, |P.s e| ≤ t) → Closure.scale l t ≤ 1 → Y ≤ Z →
      let y := fun e => 2^l * P.s e
      let M := P.angular (Prism.raised P.s l) d
      (∫ s in Set.Icc t (1-t), Passage.work P.u P.v P.J y d b h π s) ≤
        Closure.slack / (4*Closure.p) * M + Z →
      (∫ s in Set.Icc t (1-t), Passage.price P.u P.v P.J y d (CL - Real.log t) π s) ≤
        M + (D+3)*Y →
      Split.avg d (P.positive d) (Exchange.high P.u P.v P.J P.s l) ≤
        Split.avg d (P.negative d) (A.replacement P.u P.v P.J P.s l t) +
          (Closure.slack*M + C*(1+|Real.log t|)*Z) := by
  refine ⟨|coefficient A CL|+1, by positivity, ?_⟩
  intro V E _ _ _ P d t b h Y π l Z r hs hl hy y M hw hu
  have hm := P.angular_nonneg (Prism.raised P.s l) r.box
  have hc : 0 ≤ ∫ z, ((Amplify.bad h z).card : ℝ) ∂π :=
    integral_nonneg fun _ => Nat.cast_nonneg _
  have hZ := r.nonneg.trans hy
  have hi := fee_le A hCL r.net.nonneg hm hc r.count r.floor hw hu r.near hy
  have hf : coefficient A CL ≤ |coefficient A CL|+1 :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  exact (comparison A hCL P r hs hl).trans (add_le_add le_rfl
    (hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (by positivity)) hZ))))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target
end
