module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Band

/-! # Paying once for each wall layer and once for the bed

The two physical endpoints of each slit use the same straight bound.
The logarithm arises only from the number of wall layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot

def Opened (S : Finset Sweep.Site → ℝ) (q D : ℝ) : Prop :=
  ∀ {s : ℝ} {A C T : Set ℂ}, 0 < s → Sweep.Window A → Sweep.Window C → Sweep.Window T →
    SlitData q s A C T → charge S A C T ≤ D + 2*G S (ρ*s) (ρ*s/8) (q*(ρ*s))

variable {S : Finset Sweep.Site → ℝ} {r W H t q q₀ D A : ℝ}

private theorem apply_cut (h : Opened S q₀ D) (hr : 0 < r)
    (hg : ∀ u : ℝ, 0 < u → u ≤ r → G S u (u/8) (q₀*u) ≤ A)
    {s : ℝ} (hs : 0 < s) (hw : s ≤ 5*r) {X C T : Set ℂ}
    (hx : Sweep.Window X) (hc : Sweep.Window C) (ht : Sweep.Window T)
    (hc' : Nonempty (SlitData q₀ s (X \ C) C T)) :
    charge S (X \ C) C T ≤ D + 2*A := by
  have hr' : 0 < ρ*s := by unfold ρ; positivity
  have hu : ρ*s ≤ r := by unfold ρ; linarith only [hw,hr]
  exact (h hs (hx.sdiff hc) hc ht hc'.some).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg _ hr' hu) zero_le_two))

theorem Opened.wall (h : Opened S q₀ D) (hq₀ : 0 < q₀) (hq₁ : q₀ ≤ 1/8000)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hr : 0 < r)
    (hg : ∀ u : ℝ, 0 < u → u ≤ r → G S u (u/8) (q₀*u) ≤ A)
    (hq : 0 < q) (hu : q ≤ 1/8000) (hW : r ≤ W) (hw : W ≤ 5*r)
    (hH : r/3 ≤ H) (hh : H ≤ r) :
    flank S r q W (1/128) H - flank S r q W (-(1/128)) H ≤
      100*(1+|Real.log q|)*(D+2*A) := by
  refine Band.bound hr hW hw hq hu (by positivity) ?_ ?_ ?_
  · exact apply_cut h hr hg (hr.trans_le hW) hw (window_panel ..) (window_panel ..)
      (window_far ..) (Slit.first hq₀ hq₁ hr hq hu hW hw hH hh)
  · intro s hs hs'
    exact apply_cut h hr hg hs (by linarith only [hs',hw,hr]) (window_panel ..)
      (window_panel ..) (window_far ..) (Slit.middle hq₀ hq₁ hr hq hu hW hw hH hh hs hs')
  intro s hs hs'
  have hq' : q^2 ≤ 1 := pow_le_one₀ hq.le (by linarith only [hu])
  exact apply_cut h hr hg hs (by linarith only [hs',hr,mul_le_of_le_one_left hr.le hq'])
    (window_panel ..) (window_panel ..) (window_far ..)
    (Slit.last hq₀ hq₁ hr hq hu hW hw hH hh hs hs')

theorem Opened.bed (h : Opened S q₀ D) (hq₀ : 0 < q₀) (hq₁ : q₀ ≤ 1/8000)
    (_hD : 0 ≤ D) (_hA : 0 ≤ A) (hr : 0 < r)
    (hg : ∀ u : ℝ, 0 < u → u ≤ r → G S u (u/8) (q₀*u) ≤ A)
    (ht : |t| ≤ 1/256) : base S r t r - base S r t (r/3) ≤ D+2*A := by
  have hh : Rim.bed r t (r/3) ⊆ Rim.bed r t r := by
    intro z hz
    exact ⟨hz.1,hz.2.1,by linarith only [hz.2.2,hr]⟩
  have hm := mutual_left S (window_bed r t (r/3))
    ((window_bed r t r).sdiff (window_bed r t (r/3))) (window_deep r)
  rw [union_sdiff_cancel hh] at hm
  rw [base,base,hm,add_sub_cancel_left]
  exact apply_cut h hr hg hr (by linarith only [hr])
    (window_bed ..) (window_bed ..) (window_deep ..) (Slit.bottom hq₀ hq₁ hr ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
