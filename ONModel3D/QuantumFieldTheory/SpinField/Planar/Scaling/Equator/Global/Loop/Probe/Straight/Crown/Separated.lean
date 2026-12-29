module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Budget
public import UniqueCFT.Geometry.Crown.Separation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Budget

/-! At a fixed layout all discrete disk costs eventually hold simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter MeasureTheory
open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Crown.Layout
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Polygon UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Window.Pulse

variable {g : UniqueCFT.Geometry.Crown.Layout} {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ}
open UniqueCFT.Entropy.Half

variable {P Q : Set ℂ}

theorem fixed_cover {J : Finset UniqueCFT.Entropy.Half.Disk} {E : ℝ}
    (h : Tube.Box S U R) (hs : SiteBound S M) (hw : Tube.Box.Bound U R ω C d)
    (hp : Disjoint P Q) (hj : (J.card : ℝ) * (3*price M C d) ≤ E)
    (hJ : ∀ z ∈ J, 0 < z.2) (hq : ∀ z ∈ J, ∀ w ∈ Q, 4*z.2 ≤ ‖w-z.1‖)
    (ha : ∀ i, position ω i ∈ P → ∃ z ∈ J, ‖position ω i-z.1‖ ≤ z.2) :
    ∀ᶠ k in atTop, Budget (U k) (R k) (clip (U k) (position ω) P)
      (clip (U k) (position ω) Q) E := by
  have he := (eventually_all_finset J).mpr fun z hz =>
    (ready_at h hs hw z.1 (hJ z hz)).and (ready_at h hs hw z.1 (mul_pos two_pos (hJ z hz)))
  filter_upwards [he,h.finite] with k hk hl
  have hb := covered hl (sub (U k) (position ω) P) (sub (U k) (position ω) Q)
    (Rectangle.disjoint _ _ hp) hk (fun z hz _ hi => hq z hz _ ((mem_clip _ _).mp hi).2)
    (fun _ hi => ha _ ((mem_clip _ _).mp hi).2)
  exact ⟨hb.disjoint,fun Z hZ => (hb.bound Z hZ).trans hj⟩

theorem separated_budget (h : Tube.Box S U R) (hs : SiteBound S M) (hc : 0 ≤ C)
    (hw : Tube.Box.Bound U R ω C d) (hp : g.Separated P Q) :
    ∀ᶠ k in atTop, Budget (U k) (R k) (clip (U k) (position ω) P)
      (clip (U k) (position ω) Q) ((1600*(3*price M C d))*(1+g.R/g.δ)^2) := by
  have hb : Bornology.IsBounded P := isBounded_iff_forall_norm_le.mpr ⟨2*g.R,fun _ hi => (hp _ hi).1⟩
  have ht (i) (hi : i ∈ sites ω P) := hp _ ((mem_sites hb).mp hi)
  obtain ⟨J,hj,hz,ha⟩ := g.disk_cover (position ω) (sites ω P) (fun i hi => (ht i hi).1)
  refine fixed_cover (J := J) h hs hw hp.disjoint ?_ ?_ ?_
    (fun i hi => ha i ((mem_sites hb).mpr hi))
  · refine (mul_le_mul_of_nonneg_right hj (mul_nonneg (by norm_num) (price_nonneg hc M d))).trans_eq ?_
    ring
  · intro z hi
    rw [(hz z hi).1]
    exact div_pos g.positive (by norm_num)
  intro z hi w hw'
  obtain ⟨hr,i,hi',hu⟩ := hz z hi
  have hd := (ht i hi').2 _ hw'
  have he := dist_triangle_right (position ω i) w z.1
  simp only [dist_eq_norm] at hd he
  linarith only [hd,he,hu,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
