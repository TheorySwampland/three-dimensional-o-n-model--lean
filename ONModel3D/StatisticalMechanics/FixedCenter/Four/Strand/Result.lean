module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Gap
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Weak

/-! Strong-edge comparison on arbitrary finite graphs. Only the two
selected edges require positive strengths. The constants in the
exponential remainder and the main term are absolute.
See centerstep/strand.md (3)–(5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

theorem Link.large (h : Link u v k c) (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e)
    (t : E → ℝ) (hk : 0 < J k) (hc : 0 < J c) (hr : 512 ≤ Real.sqrt (J c))
    (hs : 512 * J k ≤ Real.sqrt (J c)) (hl : Real.sqrt (J c) ≤ slope u v J t k) :
    1 / 256 * min (slope u v J t k) (J c) ≤ slope u v J t k - slope u v J t c := by
  have hr' : Real.sqrt (J c) ≤ J c := by nlinarith only [Real.sq_sqrt hc.le, hr]
  have hm := le_min hl hr'
  have he := clipped_ge hoff hJ t hk (by linarith only [hs,hk,hl])
    (by linarith only [hr,hl]) c
  linarith only [hm, hr, hs, he, h.slope_gap hoff hJ t hk hc]

/-- A single estimate for the two regimes. The weak-bond slope may be
arbitrarily large, so the lower bound is clipped at the strength of the
other bond. -/
theorem Link.strong (h : Link u v k c) (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e)
    (t : E → ℝ) (hk : 0 < J k) (hc : (512:ℝ)^4 ≤ J c) (hh : J k ≤ J c ^ (1/4:ℝ)) :
    1 / 256 * min (slope u v J t k) (J c) - 20*Real.exp (-(Real.sqrt (J c))) ≤
      slope u v J t k - slope u v J t c := by
  obtain ⟨hr,hs⟩ := separation hc hh
  have hc₀ : 0 < J c := lt_of_lt_of_le (by norm_num) hc
  rcases _root_.le_total (slope u v J t k) (Real.sqrt (J c)) with hl | hl
  · have he := h.weak hoff hJ t hc₀ (by linarith only [hr]) (by linarith only [hs,hk]) hl
    linarith only [he, Arrow.slope_nonneg u v hJ t k, min_le_left (slope u v J t k) (J c)]
  · exact (sub_le_self _ (by positivity)).trans
      (h.large hoff hJ t hk hc₀ (by linarith only [hr]) hs hl)

theorem Link.estimate (h : Link u v k c) (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e)
    (t : E → ℝ) (hk : 0 < J k) (hc : (512:ℝ)^4 ≤ J c) (hh : J k ≤ J c ^ (1/4:ℝ)) :
    0 ≤ slope u v J t c ∧ slope u v J t c ≤ slope u v J t k ∧
      1 / 256 * min (slope u v J t k) (J c) - 20*Real.exp (-(Real.sqrt (J c))) ≤
      slope u v J t k - slope u v J t c := by
  obtain ⟨hr,hs⟩ := separation hc hh
  have hj : J k ≤ J c := by nlinarith only [Real.sq_sqrt (hJ c), hr, hs, hk]
  exact ⟨Arrow.slope_nonneg u v hJ t c, h.order hoff hJ t hj, h.strong hoff hJ t hk hc hh⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
