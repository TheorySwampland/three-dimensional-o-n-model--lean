module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The shrinking scale is fixed before either endpoint is
chosen. Its smoothing radius eventually fits inside it for
every fixed table of magnetic prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion
open Critical Stress.Fixed
open scoped Topology

structure Route (u : Ultrafilter ℕ) (F : ℕ → Frame) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (a r x l : ℕ → ℝ) (C : ℝ) (φ : ℝ → ℝ) : Prop where
  setup : Setup u F ν (Reference.reading F a)
  fine : Fine u F
  calibration : Reference.Calibration u F a φ
  power : Tendsto r u (𝓝 0)
  hole : Tendsto l u (𝓝 0)
  slice : ∀ᶠ i in u, Slice (F i) C (a i) (r i) (x i) (l i)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C B K H σ d m b : ℝ} {a r x l v : ℕ → ℝ} {φ : ℝ → ℝ}
    {p : ℕ → Site} {g w : ℕ → Point 2 → ℝ}

theorem Route.prepared (h : Route u F ν a r x l C φ) (P : Pricing ν B) :
    ∀ᶠ i in u, Prepared P (F i) (l i) := by
  have ht := h.hole.const_mul P.U
  rw [mul_zero] at ht
  filter_upwards [h.setup.top.eventually_ge_atTop 0, h.setup.smooth,
    h.fine.eventually (eventually_ge_atTop (P.size:ℝ)), ht.eventually_le_const one_pos,
    h.hole.eventually_le_const (by norm_num : (0:ℝ) < 1/8),h.slice] with i hi hi' hj hk hl hs
  refine ⟨h.setup.state i,hi,hi',hj,?_,by linarith only [hl]⟩
  have hp := (exp_pos _).trans_le hs.scale
  refine (mul_le_mul_of_nonneg_left hs.small (by linarith only [P.spin.size] : 0 ≤ P.U)).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left hp.le hk

theorem Route.shortens (h : Route u F ν a r x l C φ) (P : Pricing ν B) (T : Rate ν)
    (hb : b ≤ 1) (hd : T.margin*b = d) (hd' : 0 < d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hk : Edge K) (hK : 0 < K)
    (hf : ∀ᶠ i in u, PositiveSource (g i) B) (hH : 0 ≤ H)
    (hh : ∀ᶠ i in u, Regular (g i) ((F i).position (p i)) σ H b)
    (hc : ∀ᶠ i in u, |(F i).correction b (p i) (w i) / a i| ≤ m)
    (hv : ∀ᶠ i in u, v i ∈ Icc (l i) b) (hv' : Tendsto v u (𝓝 0)) :
    Shortens u F a v p g w d (fullCost P T C K H σ d m) := by
  have hp := h.power.eventually_le_const (half_pos hσ.1)
  have he := (h.slice.and (h.prepared P)).and (hp.and (hf.and (hh.and (hc.and hv))))
  constructor
  · filter_upwards [he] with i hi
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅,h₆,h₇⟩ := hi
    exact (h₁.leg h₂ hb hd hs hσ h₃ hk hK h₄ hH h₅ h₆ h₇).1
  intro ε hε
  have ht := ((tendsto_exp_neg_atTop_nhds_zero.div_const d).rpow_const
    (.inr (half_pos hσ.1).le)).const_mul (diffCost P T C K H σ d)
  rw [zero_div,Real.zero_rpow (half_pos hσ.1).ne',mul_zero] at ht
  have hb' : 0 < b := (pos_of_mul_pos_right (hd.symm ▸ hd' : 0 < T.margin*b)
    (by linarith only [T.margin_ge]))
  filter_upwards [ht.eventually_le_const hε,tendsto_exp_neg_atTop_nhds_zero.eventually_le_const hb']
    with y hy hy'
  filter_upwards [he,hv'.eventually_le_const (exp_pos (-y))] with i hi hj
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅,h₆,h₇⟩ := hi
  exact ((h₁.leg h₂ hb hd hs hσ h₃ hk hK h₄ hH h₅ h₆ h₇).2 _
    ⟨hj,hy'⟩).mono hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
