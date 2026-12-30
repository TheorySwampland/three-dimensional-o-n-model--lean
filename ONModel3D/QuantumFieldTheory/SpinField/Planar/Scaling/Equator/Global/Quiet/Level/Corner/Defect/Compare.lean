module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Defect.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer the four-region estimate from a commutant preparation
to its limit. Both compensations and both label informations are paid
for by increments on the largest interval of algebras in the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Defect

open Filter MeasureTheory Set
open Level.Relative
open Corner.Mix
open Corner.Linear (BinaryMix split_small)
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t C D ε b : ℝ}
    {Y V : H →L[ℂ] H}

theorem estimate (h : Corner.Approx.Ready M x Ω) (hm : Approximable M) (hΩ : ‖Ω‖ = 1) (hε : 0 < ε) :
    Estimate M x Ω ε := by
  let δ := ε/5
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,w,v,ht,hw,hv,hw',hv',hw₁,hv₁⟩ := h.compare hm hΩ hδ
  have hx := h.1
  have hy := Corner.Approx.prepared hΩ hY
  obtain ⟨b,hb,k,hk,he⟩ := prepared_estimate hΩ hY hδ
  have ha := ((((hk.add (allow_reading hΩ hw hw')).add (allow_reading hΩ hv hv')).add
    (allow_label M hw₁)).add (allow_label M hv₁))
  refine ⟨b,hb,_,ha.weaken (by unfold δ; linarith),?_⟩
  intro P Q Z d t ht' hc
  have hP : P ≤ join P Z := le_join_left ..
  have hQ : Q ≤ join Q Z := le_join_left ..
  have ho := hQ.trans d.outer
  have hj := join_mono d.mono (le_refl Z)
  have hl := hj.trans d.outer
  have h₁ := (ht.mono ho).gain d.second d.first d.mono hΩ
    (hx.mono hΩ ho) (hw.mono hΩ ho) (hy.mono hΩ ho) (hv.mono hΩ ho)
  have h₂ := (ht.flip.mono d.outer).gain d.high d.low hj hΩ
    (hy.mono hΩ d.outer) (hv.mono hΩ d.outer) (hx.mono hΩ d.outer) (hw.mono hΩ d.outer)
  have h₃ := he d t ht' hc
  have h₄ := reading_mono (hv.mono hΩ d.outer) hΩ hQ
  have h₅ := reading_mono (hw.mono hΩ hl) hΩ hP
  have h₆ := label_mono hQ x w
  have h₇ := label_mono hP (Y Ω) v
  have h₈ := mul_le_mul_of_nonneg_right (show δ ≤ ε by unfold δ; linarith only [hε]) ht'.le
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Defect
