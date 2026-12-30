module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Collar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope on a shoulder converts radial error to distance from
its selected point. The constants are shared by both crossings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge

open Set Real Metric
open scoped ComplexConjugate

variable {c z w : ℂ} {u : Circle} {s e t : ℝ} {N : Set ℂ}

private theorem horizontal_error {x y a b r : ℝ} (hs : 0 < s)
    (hr : 0 ≤ r) (hr' : r < 16*s)
    (hx : x^2+y^2 = r^2) (ha : a^2+b^2 = (15*s)^2)
    (hl : 27*s ≤ |x+a|) (hu : |y+b| ≤ 4*s)
    (h : |y-b| ≤ |x-a|) :
    |x-a| ≤ 2*|r - 15*s| := by
  have he : (x-a)*(x+a) = (r-15*s)*(r+15*s)-(y-b)*(y+b) := by
    linarith only [hx,ha]
  have hv : |(x-a)*(x+a)| ≤ |(r-15*s)*(r+15*s)|+|(y-b)*(y+b)| := by
    rw [he]
    exact abs_sub _ _
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show 0 < r+15*s by linarith only [hr,hs])] at hv
  have hi := mul_le_mul_of_nonneg_left hl (abs_nonneg (x-a))
  have hj := mul_le_mul h hu (abs_nonneg _) (abs_nonneg _)
  have hk := mul_le_mul_of_nonneg_left (by linarith only [hr'] : r+15*s ≤ 31*s)
    (abs_nonneg (r-15*s))
  apply le_of_mul_le_mul_right _ hs
  linarith only [hi,hj,hk,hv,mul_nonneg (abs_nonneg (r-15*s)) hs.le]

theorem Shoulder.near (h : Shoulder N c u s e) (hs : 0 < s) (he : |e| = 1)
    (hp : Inner c u s e w) (hw : dist w c = 15*s) (hr : dist w h.center = h.radius)
    (hz : z ∈ frontier N) (hc : Collar c u s e z) (hd : |dist z c - 15*s| < s) :
    dist z w ≤ 4*|dist z c - 15*s| := by
  have hy := h.slope z hc.band (h.boundary he hs hz hc) w hp.band hr
  have ht := coord_sq c u w
  rw [hw] at ht
  have h₁ : 27*s ≤ |(coord c u z).re+(coord c u w).re| := by
    rw [← one_mul |(coord c u z).re+(coord c u w).re|,← he,← abs_mul,mul_add]
    exact (by linarith only [hc.x.1,hp.x.1] : 27*s ≤ e*(coord c u z).re+e*(coord c u w).re).trans
      (le_abs_self _)
  have h₂ : |(coord c u z).im+(coord c u w).im| ≤ 4*s :=
    (abs_add_le _ _).trans (by linarith only [hc.y,hp.y])
  have h₃ := horizontal_error hs dist_nonneg
    (by linarith only [(abs_lt.mp hd).2]) (coord_sq c u z) ht h₁ h₂ hy
  exact (dist_le c u z w).trans (by linarith only [hy,h₃])

theorem two_points (h : Inner c u s 1 z) (h' : Inner c u s (-1) w) :
    100*(1/100000)*(24*s) ≤ dist z w := by
  have he := (le_abs_self _).trans (horizontal c u z w)
  linarith only [he,h.x.1,h.x.2,h'.x.1]

theorem Sides.chart (h : Sides N c u s) :
    Nonempty (Read.Cut.Chart N c (24*s) (1/100000) 2) := by
  classical
  have hp : |(1:ℝ)| = 1 := abs_one
  have hm : |(-1:ℝ)| = 1 := by norm_num
  obtain ⟨a⟩ := h.shoulders _ hp
  obtain ⟨b⟩ := h.shoulders _ hm
  obtain ⟨p,hi,hd,hr⟩ := a.point_exists h.pos hp
  obtain ⟨q,hj,he,ht⟩ := b.point_exists h.pos hm
  let S : Finset ℂ := {p,q}
  have hS {z} : z ∈ S ↔ z = p ∨ z = q := by simp [S]
  have hc (z : ℂ) (hz : z ∈ S) : Read.Cut.RoundAt N z (100*(1/100000)*(24*s)) := by
    rcases hS.mp hz with rfl|rfl
    · exact a.circle hp h.pos hi hr
    exact b.circle hm h.pos hj ht
  have hs := h.pos
  have hs' : 0 < 100*(1/100000)*(24*s) := by positivity
  refine ⟨h.opened,⟨15*s,?_,s,?_,4,by norm_num,S,?_,?_,
    fun z hz => (hc z hz).patch hs'⟩,by norm_num,?_,?_,?_,?_,hc⟩
  · constructor <;> linarith only [hs]
  · constructor <;> linarith only [hs]
  · intro z hz
    rcases hS.mp hz with rfl|rfl
    · exact hd
    exact he
  · intro z hz hu
    obtain ⟨e,hh,hl⟩ := h.locate hz hu
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hh with rfl|rfl
    · exact ⟨p,hS.mpr (.inl rfl),a.near hs hp hi hd hr hz hl hu⟩
    exact ⟨q,hS.mpr (.inr rfl),b.near hs hm hj he ht hz hl hu⟩
  · norm_num
  · linarith only [hs]
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro z hz w hw hn
  rcases hS.mp hz with rfl|rfl <;> rcases hS.mp hw with rfl|rfl
  · exact (hn rfl).elim
  · exact two_points hi hj
  · exact (two_points hi hj).trans_eq (dist_comm _ _)
  exact (hn rfl).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge
