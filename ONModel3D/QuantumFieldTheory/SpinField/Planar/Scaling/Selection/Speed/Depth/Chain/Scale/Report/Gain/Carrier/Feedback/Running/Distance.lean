module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite-time response estimate on a measured price window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Filter Real MeasureTheory NonGaussian Reference
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Meet (PositiveScale)
open Variation (shifted)
open scoped Topology
open Critical Stress Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)

universe u

theorem moving_of_available {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ (κ : ℝ) (m : ℕ),
    ∃ H₀ ≥ (1:ℝ), ∀ H ≥ H₀, ∀ J a : ℕ, ∃ C > (0:ℝ), ∃ b : ℕ,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {K : Channel (width m) A} (hc : Meet.Mixing.Interior K) (_ : (0 : Site) ∉ K.cell)
      {ε : ℝ} {l : Filter ℕ} {w : ℕ → ℝ} {q : ℕ → ℤ → Letters A}
      (_ : Gain.Interior.Available ν hc ε l w q) (_ : ε ≤ η) (_ : 0 < m)
      (_ : PositiveScale l w)
      {m' : ℕ} (_ : 0 < m') (D : Detector A X)
      {p : ℕ → ℤ → Letters A} {v : Letters A}
      (hκ : 0 < κ) {k : ℕ} {σ B : ℝ} (Z : ℝ),
      Track l w K v p κ → ∀ hq : Track l w K v q κ,
      N₀+2 ≤ 2*J → 2 ≤ k → k ≤ J → 3 ≤ (N₀:ℝ) * (conjExponent (k:ℝ)-1) →
      0 < σ → σ ≤ 1 → C₀ ≤ B →
      ∀ᶠ x in sample l w m' Z, controls D p q (2*J) a σ (2*B) x →
        let y := price D p q x ^ σ
        ∃ T : ℕ, 0 < T ∧ (T:ℝ) ≤ C₀ * (1-log y) ∧
        ∃ s : ℕ → ℕ, ∃ h : ∀ N, N ≤ s N,
          (∀ N, N+16 ≤ s N) ∧
          (∀ N : ℕ, H * (1+(N:ℝ)+(1-log y)) ≤ s N) ∧
          (∀ N : ℕ, (s N:ℝ) ≤ C₀ * (H+3) * (1+(N:ℝ)+(1-log y))) ∧
        ∀ j : ℤ, (j.natAbs:ℝ) ≤ B * (1-log (price D p q x)) →
        ∀ (b' : ℕ) (U : ℝ), 0 ≤ U →
          Tested (K := K) hc hκ (q := shifted q x j)
            (fun i => hq.floor x.1.1 (x.1.2.val+j+i)) (shifted p x j) k N₀ b' T y U s h →
          strong k (max b b') p q x.1.1 (x.1.2.val+j) ≤ U + C*y^(7/4:ℝ) := by
  obtain ⟨η,hη,L₀,h⟩ := response hν
  refine ⟨η,hη,fun N₀ => ?_⟩
  obtain ⟨C₀,hC₀,h₀⟩ := h N₀
  refine ⟨C₀,hC₀,fun κ m => ?_⟩
  obtain ⟨H₀,hH₀,h₁⟩ := h₀ κ m
  refine ⟨H₀,hH₀,fun H hH => ?_⟩
  obtain ⟨δ₀,hδ₀,_,h₂⟩ := h₁ H hH
  intro J a
  obtain ⟨C,hC,b,h₃⟩ := h₂ J a
  refine ⟨C,hC,b,?_⟩
  intro A _ _ _ _ X _ _ K hc ho ε l w q u hε hm hw m' hm' D p v hκ k σ B Z hp hq hN hk hJ hN' hσ hσ' hB
  have hpq := price_scale hp hq hw D m' Z
  have hy : Tendsto (fun x => price D p q x ^ σ) (sample l w m' Z) (𝓝 0) := by
    simpa only [Real.zero_rpow hσ.ne'] using hpq.zero.rpow_const (Or.inr hσ.le)
  filter_upwards [hpq.pos,hpq.zero.eventually_le_const one_pos,hy.eventually_le_const hδ₀,
    u.along L₀ hw hm' D Z (hC₀.trans_le hB) (2*J) a σ hp hq]
    with x hx hx' hx₀ hxI hcontrol
  intro y
  obtain ⟨T,hT,hT',s,hs,hs₀,hs₁,hs₂,h₄⟩ := h₃ y (rpow_pos_of_pos hx _) hx₀
  refine ⟨T,hT,hT',s,hs,hs₀,hs₁,hs₂,?_⟩
  have hlog := Real.log_nonpos hx.le hx'
  have hy' : 1-log y ≤ 1-log (price D p q x) := by
    rw [show y = price D p q x ^ σ from rfl,Real.log_rpow hx]
    linarith only [mul_le_mul_of_nonpos_right hσ' hlog]
  have hT₀ : (T:ℝ) ≤ B * (1-log (price D p q x)) :=
    hT'.trans ((mul_le_mul_of_nonneg_left hy' hC₀.le).trans
      (mul_le_mul_of_nonneg_right hB (by linarith only [hlog])))
  intro j hj b' U hU htest
  have hI := hxI hcontrol j hj T hT₀
  have hfinal := h₄ hc hκ hI ho hm hε hN hk hJ hN' hU htest
  simpa only [strong,shifted,Nat.cast_zero,add_zero] using hfinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
