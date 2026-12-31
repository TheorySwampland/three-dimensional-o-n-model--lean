module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select horizontal cut sizes avoiding all changes of supporting
hemisphere, including those next to a straight side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Metric Set Pivot

structure Piece (D : Set ℂ) (r s : ℝ) : Prop where
  edge : OnSide D (sides r (r/10000) (-1)) r (1/10^18)
  centre : OnSide D (ball 0 s) r (1/10^18)
  arcs : ∃ J : Finset ℝ, J.card < 20 ∧ ∀ t ∈ Ioc 0 (r-r/10000),
    ∀ a ∈ Icc (t/10^12) (t/10^6), clear J t a → ∀ e : ℝ, |e| = 1 →
      OnSide D (margin t a e) r (1/10^18)

variable {r s l g : ℝ} {D W : Set ℂ}

theorem Piece.route (h : Piece D r s) (p : Pivot.Strip D W r l s g)
    (hl : l ≤ 1/10^15) : Orbit.Route D r l g := by
  have ht := p.size.1
  have ha := p.graph.tilted p.arc p.time
  have hb := p.graph.tilted p.arc (t := 0) ⟨le_rfl,by norm_num⟩
  rw [swing_zero] at hb
  have hm : |l| ≤ 1/10^15 := by rwa [abs_of_nonneg p.time.1]
  refine ⟨h.edge.shoulder (by norm_num) hb p.floor (by norm_num) (by positivity)
    ⟨ht.le,by linarith only [ht]⟩ (by linarith only [ht]) (end_small ht),?_,?_⟩
  · intro t hu
    obtain ⟨J,hJ,hj⟩ := h.arcs
    obtain ⟨a,hs,hc⟩ := choose_scale hu.1 hJ
    have hp : 0 < a := by linarith only [hs.1,hu.1]
    have hi : t ∈ Icc 0 (10^12*a) := ⟨hu.1.le,by linarith only [hs.1]⟩
    have hr : a ≤ r := by linarith only [hs.2,hu.2,ht]
    have hn : |(-1:ℝ)| = 1 := by norm_num
    have hh := hj t hu a hs hc
    exact ⟨a,hs,((hh _ hn).restrict (sides_margin hp)).shoulder (by norm_num)
      hb p.floor hn hp hi hr (mid_small ht hu hs.2 hn),
      ((hh _ abs_one).swing hm fun _ hz => spin_margin hm abs_one hp hi hz).shoulder
        le_rfl ha p.roof abs_one hp hi hr (mid_small ht hu hs.2 abs_one)⟩
  intro t hu e he
  have hi : sides 0 t e ⊆ ball 0 s := fun _ hz =>
    mem_ball_zero_iff.mpr ((sides_norm le_rfl he hz).trans_le
      (by linarith only [hu.2,p.inside,p.positive]))
  have hg := h.centre.swing (U := sides 0 t e) hm fun z hz =>
    mem_ball_zero_iff.mpr (by rw [spin_norm]; exact mem_ball_zero_iff.mp (hi hz))
  have h₀ := hg.shoulder le_rfl ha p.roof he hu.1
    ⟨le_rfl,by linarith only [hu.1]⟩ (by linarith only [p.inside,p.small,hu.1,hu.2])
    (hi.trans (ball_subset_ball p.small))
  simpa only [Complex.ofReal_zero] using h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
