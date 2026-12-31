module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Reflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First center the display and place the observed set in an
open rectangle. Its four line segments can be removed when
passing to the opposite side of the given half plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Biarc
open Strong.Hinge (Display Paid)
open Strong.Opening (frameCharge)
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

def panel (l s : ℝ) := Corner.Thin.strip (l/10^5) 0 (4*thickness s)

variable {l s C : ℝ} {Y F : Set ℂ}

theorem panel_open (l s : ℝ) : IsOpen (panel l s) := Corner.Thin.strip_open _ _ _

theorem Scale.panel_test (h : Scale l s) : Test l s (panel l s) :=
  ⟨h,fun _ hz => hz.1,fun _ hz => (abs_of_pos hz.2.1).trans_le hz.2.2.le⟩

theorem Scale.panel_small (h : Scale l s) : panel l s ⊆ ball 0 l :=
  fun _ hz => mem_ball_zero_iff.mpr ((h.panel_test.small hz).trans
    (by linarith only [h.length.1]))

theorem Scale.panel_contains (h : Scale l s)
    (hd : Display (Pivot.axis 0) 0 l (thickness s) F Y) :
    Y ⊆ panel l s := by
  have hh : ∀ z ∈ Y, 0 ≤ z.im := by
    have hm := hd.disjoint
    rw [← bottom_arc] at hm
    exact fun z hz => le_of_not_gt fun hy => disjoint_left.mp hm hy hz
  intro z hz
  have hi := hd.localizes hz
  rw [Frame.disk,Pivot.axis_base] at hi
  have hn := Strong.Chord.near_bound (z := 0) (by norm_num)
    (show l/1000000 ≤ 1/10 by linarith only [length_small h.length]) hi
  rw [dist_zero_right] at hn
  have hp : 0 < z.im := Strong.Hinge.half_axis hh (by rw [hd.opened.interior_eq]; exact hz)
  refine ⟨(Complex.abs_re_le_norm z).trans_lt (by linarith only [hn,h.length.1]),hp,?_⟩
  have he := (hd.edge z hz).1
  rw [Pivot.level_score,Pivot.level,neg_zero,Pivot.spin_zero,zero_mul,zero_div,zero_sub,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
  have hu : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith only [hn,length_small h.length])
  linarith only [he,mul_le_mul_of_nonneg_left hu (thickness_pos s).le,thickness_pos s]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ}
local notation "𝓜" => planeNet G.net

theorem panel_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (l s : ℝ) :
    Seam 𝓜 (frontier (panel l s)) := by
  have ha : panel l s = {z : ℂ | |z.re| < l/10^5} ∩
      ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < 4*thickness s}) := rfl
  rw [ha]
  refine rim_inter m ?_ (rim_inter m ?_ ?_)
  · refine ((line_re m hr (l/10^5)).union (line_re m hr (-(l/10^5)))).mono m ?_ isClosed_frontier
    intro z hz
    have h : |z.re| = l/10^5 := frontier_lt_subset_eq Complex.continuous_re.abs continuous_const hz
    rcases le_total 0 z.re with h₁|h₁
    · exact .inl ((abs_of_nonneg h₁).symm.trans h)
    exact .inr (by change z.re = _; rw [← h,abs_of_nonpos h₁,neg_neg])
  · exact (line_im m hr 0).mono m (fun _ hz =>
      Eq.symm (frontier_lt_subset_eq continuous_const Complex.continuous_im hz)) isClosed_frontier
  exact (line_im m hr (4*thickness s)).mono m
    (fun _ hz => frontier_lt_subset_eq Complex.continuous_im continuous_const hz) isClosed_frontier

theorem centered (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (v : Vacuum (ξ T)) (h : Scale l s)
    (hp : frameCharge (ξ T) 𝓜 bottom (ball 0 l) (panel l s) ≤ ENNReal.ofReal C) :
    Paid (ξ T) 𝓜 l (thickness s) 0 C := by
  intro f F Y hd
  have hn : -(3/4:ℝ) ≤ (Pivot.axis 0).base 0 := by change -(3/4:ℝ) ≤ 1; norm_num
  obtain ⟨e⟩ := Frame.change_frame hr hl hd.anchor hn
  obtain ⟨Z,hZ,he⟩ := hd.move m v.unit e (e.source T)
    ⟨h.length.1,h.length.2.trans (by norm_num [limit])⟩ hn
  rw [← bottom_arc] at he
  have hz := h.panel_contains hZ
  have hu : ball (0:ℂ) l ⊆ (Pivot.axis 0).disk l := by
    intro z hz
    rw [Frame.disk,Pivot.axis_base]
    exact (Strong.Chord.contract z 0).trans_lt (mem_ball_iff_norm.mp hz)
  have ha := hZ.disjoint
  rw [← bottom_arc] at ha
  refine he.trans ((Strong.Hinge.narrow_frame m v.unit bottom_open hZ.frame isOpen_ball
    (Refined.Cell.disk m 0 h.length.1) hu ha (hz.trans h.panel_small)).trans ?_)
  exact (chargeAt_mono _ _ _ (m.planar.isotone hz)).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
