module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Window
import Mathlib.Tactic.Linarith

/-! Add the chart and clipping circles once for both sides of the clipped boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail

open Set Metric Filter Real
open Refined.Cell (envelope chartRadius)
open Refined.Dyadic (Original Spaced step)
open scoped Topology Classical

variable {C R h s κ t B γ : ℝ} {p : ℂ} {n j k : ℕ} {U A E F : Set ℂ}
    {K J : Finset (ℂ × ℝ)} {i : ℂ × ℝ}

theorem Window.original (w : Window C h R p κ) (g : Rim n C h E) :
    ∃ J, Good J (n+2) (C+12) R ∧
      Original (envelope κ) (ball p R ∩ E) J ∧
      Original (envelope κ) (ball p R \ closure E) J := by
  obtain ⟨K,hK,he,hk,hg⟩ := g.circles
  have h₀ := w.one
  have hp := w.size.1
  have hi := w.size.2
  have hr := Dyadic.fourth_le hp (hi.trans (by norm_num))
  have hb : Good K n (C+12) R := by
    refine ⟨hK,⟨fun i h => w.thin.trans (hk i h).2.1,
      fun i h j k d => w.thin.trans (hg i h j k d)⟩,fun i h => ?_⟩
    exact ⟨(hk i h).1.trans (by linarith only),
      (hk i h).2.2.1.trans (by linarith only [h₀])⟩
  let v := (p,R)
  let u := ((0:ℂ),chartRadius κ)
  have hv : Good (insert v K) (n+1) (C+12) R :=
    hb.insert (w.center.trans (by linarith only [h₀])) ⟨hr,by change R ≤ _; linarith only [hi,h₀]⟩
      (fun j hj => w.gap _ (hk j hj).2.2.2)
  have h₁ := Cell.chart_large w.ratio
  have h₂ : chartRadius κ ≤ 5 := by unfold chartRadius; linarith only [w.ratio.2]
  let J := insert u (insert v K)
  have hu : Good J (n+2) (C+12) R := by
    refine hv.insert ?_ ?_ ?_
    · change ‖(0:ℂ)‖ ≤ _
      rw [norm_zero]
      linarith only [h₀]
    · change chartRadius κ ∈ _
      exact ⟨by linarith only [hr,h₁,hi],by linarith only [h₂,h₀]⟩
    intro j hj
    have : j.2 ≤ 3 := by
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi.trans (by norm_num)
      exact (hk j hj).2.2.1
    exact le_trans (by change R^4 ≤ chartRadius κ - j.2; linarith only [this,hr,h₁,hi]) (le_abs_self _)
  have hv' : frontier (ball p R) ∪ frontier E ⊆ ⋃ i ∈ J, sphere i.1 i.2 := by
    rintro z (hz|hz)
    · exact mem_iUnion₂.mpr ⟨v,by simp [J],frontier_ball_subset_sphere hz⟩
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (he hz)
    exact mem_iUnion₂.mpr ⟨i,by simp [J,hi],hz⟩
  have H (A : Set ℂ) (hA : frontier A ⊆ frontier E) : Original (envelope κ) (ball p R ∩ A) J := by
    refine ⟨fun _ h => (pow_pos hp 4).trans_le (hu.clear.1 _ h),union_subset ?_ ?_⟩
    · exact fun _ hz => mem_iUnion₂.mpr ⟨u,by simp [J],frontier_ball_subset_sphere hz⟩
    exact (frontier_inter_subset ..).trans ((union_subset_union inter_subset_left
      (inter_subset_right.trans hA)).trans hv')
  exact ⟨J,hu,H E Subset.rfl,H (closure E)ᶜ (by rw [frontier_compl]; exact frontier_closure_subset)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail
end
