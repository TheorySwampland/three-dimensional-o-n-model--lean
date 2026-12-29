module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real accepted histories share the time horizon and the spatial
screens at every allowed recentering of a price window. -/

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

theorem moving {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ (κ : ℝ) (m : ℕ),
    ∃ H₀ ≥ (1:ℝ), ∀ H ≥ H₀, ∀ J a : ℕ, ∃ C > (0:ℝ), ∃ b : ℕ,
    ∀ {S : LatticeFamily}
      {A I : Type} [Fintype A] [Fintype I] [MeasurableSpace A] [MeasurableSingletonClass A]
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {q₀ r : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
      {ε d δ τ freq z t : ℝ} {g : I → RealTest}
      {hS : IsRawField S} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      {l : Filter ℕ} {w : ℕ → ℝ}
      (_ : Rule hν hS h hψ freq δ τ g m z t) (_ : ε ≤ η) (_ : 0 < m) (L h₀ : ℕ)
      (_ : PositiveScale l w) (_ : Reserve l w) (_ : l ≤ atTop)
      (_ : ∀ᶠ n in l, accepted ν g m z t L n)
      {m' : ℕ} (_ : 0 < m') (D : Detector (A × Tag.Bits) X)
      {p : ℕ → ℤ → Letters (A × Tag.Bits)} {v : Letters (A × Tag.Bits)}
      (hκ : 0 < κ) {k : ℕ} {σ B : ℝ} (Z : ℝ),
      let K := Tagged.Omit.channel ψ f R e freq g m z t
      let q := fun n : ℕ => Report.layers (letters hν S h ψ freq g m z t L) (n + h₀)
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
          Tested (K := K) Tagged.Omit.interior hκ (q := shifted q x j)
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
  intro S A I _ _ _ _ X _ _ q₀ r ψ f R e ε d δ τ freq z t g hS h hψ l w
    u hε hm L n₀ hw hr hl ha m' hm' D p v hκ k σ B Z K q hp hq hN hk hJ hN' hσ hσ' hB
  let _ : Nonempty A := (R 0).nonempty
  have hpq := price_scale hp hq hw D m' Z
  have hy : Tendsto (fun x => price D p q x ^ σ) (sample l w m' Z) (𝓝 0) := by
    simpa only [Real.zero_rpow hσ.ne'] using hpq.zero.rpow_const (Or.inr hσ.le)
  filter_upwards [hpq.pos,hpq.zero.eventually_le_const one_pos,hy.eventually_le_const hδ₀,
    along u hm L n₀ L₀ hw hr hl ha hm' D Z (hC₀.trans_le hB) (2*J) a σ hp hq]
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
  have hfinal := h₄ Tagged.Omit.interior hκ hI Tagged.Omit.omitted hm hε hN hk hJ hN' hU htest
  simpa only [strong,shifted,Nat.cast_zero,add_zero] using hfinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
