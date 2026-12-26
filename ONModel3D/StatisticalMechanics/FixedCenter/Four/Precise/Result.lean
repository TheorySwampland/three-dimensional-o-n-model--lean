module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Bootstrap

/-! Weighted squared prediction error before each decision in an adaptive scan.
Taking a tail indicator as the weight gives the four-power tail in center/sequence.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram
open Moderate.Record (continuous_dyadicAction readings lattice)

variable {N : ℕ+} {a b : Fin N} {k R : ℕ} {hab : a ≠ b} {β s h v C : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R}

theorem allowance_pos (hC : 0 < C) : 0 < allowance C := by
  unfold allowance
  linarith [factor_ge hC, Real.exp_pos (242 * C)]

theorem Model.estimate (m : Model hab β s h P j v C)
    {w : Table (DyadicTorus k) R N} (hw : Weight hab (dyadicAction β a b k s h) P j w)
    {F : Spin N → ℝ} (hF : F ∈ readings hab) :
    let H := dyadicAction β a b k s h
    avg H P (fun x ω σ => w x ω σ *
      (look hab H (fun τ => F (Record.lower τ x)) (pre hab H P ω (P.atSite j x) σ) σ -
        ∫ η, F (η x) ∂lattice β a b k s h) ^ 2) ≤
      4 * allowance C * (1 + Real.log v ^ 2) * Real.sqrt v * Real.sqrt (avg H P w) := by
  intro H
  have hH := continuous_dyadicAction β a b k s h
  let M := priorLaw β a b k s h
  let D := Channel.trivial (DyadicTorus k → Spin N)
  have hc := m.regular.continuous F hF
  have h₁ := pre_risk hab hH P j D m.coins le_rfl hw (deviation_continuous M hc)
  have h₂ := m.bootstrap.bound D (Budget.zero M (readings hab)) j w hw F hF
  rw [Budget.strength_zero, add_zero, loss, ← mul_assoc 4] at h₂
  refine le_trans ?_ (h₁.trans h₂)
  simp only [D, Channel.trivial_gain, deviation,
    fun x P' => centered_eq M P' _ (continuous_signal hc x)]
  exact le_rfl

theorem exists_estimate (hab : a ≠ b) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ Estimate hab β C := by
  obtain ⟨C,hC,hreg⟩ := Record.exists_regular hab hβ
  refine ⟨4 * allowance C, mul_pos (by norm_num) (allowance_pos hC), ?_⟩
  intro R k s h v hs hs1 hh hh1 hv hv1 hr he P hp j hi w hw F hF
  have m : Model hab β s h P j v C :=
    ⟨hs,hs1,hh,hh1,⟨hp.1,hp.2.1⟩,hv,hv1,hr,he,hi,hC,hreg k s h hs hs1 hh hh1⟩
  exact m.estimate hw hF

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
