module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Pole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! Reflection at the first mark makes the second mark range in a compact set. Choose one pole after taking the limit of a hypothetically unbounded sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

theorem near_anchor (x : Point 2) (hδ : 0 < δ) :
    ∃ p : Point 2, p ≠ 0 ∧ 0 < chord p x ∧ chord p x < δ := by
  have hd := Measure.dense_of_ae ((volume.ae_ne (0:Point 2)).and (volume.ae_ne x))
  have ho := isOpen_lt (Cap.smooth_chord x).continuous (continuous_const (y := δ))
  obtain ⟨p,⟨hp,hx⟩,hh⟩ := hd.exists_mem_open ho ⟨x,by
    change chord x x < δ
    rwa [Cap.chord_self]⟩
  exact ⟨p,hp,Cap.chord_positive hx,by rw [Cap.chord_comm]; exact hh⟩

theorem cover {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (hε : 0 < ε) (hδ : 0 < δ) {P : ℝ → Point 2 → Prop}
    (mono : ∀ {a b z}, 0 ≤ a → a ≤ b → P a z → P b z)
    (h : ∀ p ≠ 0, ∀ e > 0, ∃ K ≥ (0:ℝ), ∀ z, ε ≤ chord 0 z →
      chord p z ∈ Icc e δ → P K z) :
    ∃ K ≥ (0:ℝ), ∀ z, ε ≤ chord 0 z → P K z := by
  classical
  by_contra hn
  have hb (n : ℕ) : ∃ z, ε ≤ chord 0 z ∧ ¬P n z := by
    by_contra! hh
    exact hn ⟨n,Nat.cast_nonneg _,hh⟩
  choose z hz he using hb
  let y i := turn 0 (z i)
  have hy : closedBall 0 (extent ε) ∈ u.map y := by
    change ∀ᶠ i in u, y i ∈ closedBall 0 (extent ε)
    refine .of_forall fun i => ?_
    rw [mem_closedBall,dist_zero_right]
    exact turn_bound hε (hz i)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds' (u.map y) hy
  have ht : Tendsto y u (𝓝 x) := hx
  obtain ⟨p,hp,h₀,h₁⟩ := near_anchor x hδ
  obtain ⟨K,hK,hp'⟩ := h (turn 0 p) (turn_ne hp) _ (half_pos h₀)
  have hc := ((Cap.smooth_chord p).continuous.tendsto x).comp ht
  obtain ⟨i,hi,hj,hk⟩ := ((hc.eventually_const_le (half_lt_self h₀)).and
    ((hc.eventually_le_const h₁).and
      ((tendsto_natCast_atTop_atTop.mono_left hu).eventually_ge_atTop K))).exists
  have hi' : z i ≠ 0 := fun eq => hε.not_ge ((hz i).trans_eq (by rw [eq,Cap.chord_self]))
  refine he i (mono hK hk (hp' _ (hz i) ?_))
  rw [← turn_twice 0 (z i),chord_turn hp (turn_ne hi')]
  exact ⟨hi,hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
