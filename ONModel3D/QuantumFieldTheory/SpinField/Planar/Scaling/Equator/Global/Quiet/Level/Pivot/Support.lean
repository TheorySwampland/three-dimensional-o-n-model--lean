module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Pattern
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spherical plane sections in a moving pivot chart. Bounds on
the pole, its tangential component, and its height at the pivot give
the three coefficient bounds of a supporting circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set Biarc
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped RealInnerProductSpace

structure Support where
  pole : Space
  cut : ℝ

namespace Support

variable (p : Support) (f : Frame)

def score (y : Space) := p.cut - ⟪p.pole,y⟫
def lower := {y : Space | 0 < p.score y}
def reverse : Support := ⟨-p.pole,-p.cut⟩
def based (a : ℝ) : Support := ⟨f.pole a,a⟩
def vertical := ⟪p.pole,f.normal⟫
def radial := p.cut + ⟪p.pole,f.base⟫
def horizontal := ⟪p.pole,f.tangent⟫

theorem opened : IsOpen p.lower :=
  isOpen_lt continuous_const (continuous_const.sub (continuous_const.inner continuous_id))

theorem score_reverse (y : Space) : p.reverse.score y = -p.score y := by
  simp only [score,reverse,inner_neg_left]
  ring

theorem mem_reverse {y : Space} : y ∈ p.reverse.lower ↔ p.score y < 0 := by
  change 0 < p.reverse.score y ↔ _
  rw [score_reverse,neg_pos]

theorem disjoint : Disjoint p.lower p.reverse.lower :=
  disjoint_left.mpr fun _ hz hy => ((p.mem_reverse.mp hy).not_ge (le_of_lt hz))

theorem seam {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} (m : Seamless (planeNet G.net))
    (hr : Corner.Rotations G ξ) (hp : p.pole ≠ 0) :
    Seam (planeNet G.net) (frontier (stereo ⁻¹' p.lower)) := by
  refine (spherical m hr hp p.cut).mono m ?_ isClosed_frontier
  intro z hz
  have hh : 0 = p.cut-⟪p.pole,stereo z⟫ := frontier_lt_subset_eq continuous_const
    (continuous_const.sub (continuous_const.inner stereo_continuous)) hz
  exact (sub_eq_zero.mp hh.symm).symm

def curve : Curve := ⟨p.radial f / (4*p.vertical f),
  -p.horizontal f / p.vertical f,p.score f.base / p.vertical f⟩

theorem equation (z : ℂ) :
    p.score (chart f z) * (4+‖z‖^2) =
      p.radial f*‖z‖^2 - 4*p.horizontal f*z.re + 4*p.score f.base - 4*p.vertical f*z.im := by
  rw [score,chart_inner,sub_mul,div_mul_cancel₀ _ (by positivity)]
  unfold radial horizontal vertical score
  ring

variable {p f} {r : ℝ}

structure Visible (p : Support) (f : Frame) (r : ℝ) : Prop where
  scale : r ∈ Ioc (0:ℝ) (1/10^22)
  direction : 1/2 ≤ p.vertical f
  bound : |p.radial f| ≤ 100
  tilt : |p.horizontal f| ≤ 1/10^19
  offset : |p.score f.base| ≤ r/1000
  round : p.radial f ≠ 0

theorem Visible.pos (h : p.Visible f r) : 0 < p.vertical f := by
  linarith only [h.direction]

theorem Visible.pole (h : p.Visible f r) : p.pole ≠ 0 := by
  intro he
  have hh := h.pos
  rw [vertical,he,inner_zero_left] at hh
  exact lt_irrefl _ hh

theorem Visible.good (h : p.Visible f r) : (p.curve f).Good r := by
  have hp := h.pos
  unfold curve
  refine ⟨h.scale,?_,?_,?_,div_ne_zero h.round (by positivity)⟩
  · change |p.radial f / (4*p.vertical f)| ≤ 100
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*p.vertical f),
      div_le_iff₀ (by positivity)]
    linarith only [h.bound,h.direction]
  · change |-p.horizontal f / p.vertical f| ≤ 1/10^18
    rw [abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [h.tilt,h.direction]
  change |p.score f.base / p.vertical f| ≤ r/100
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [h.offset,mul_le_mul_of_nonneg_left h.direction h.scale.1.le,h.scale.1]

theorem Visible.lower (h : p.Visible f r) :
    chart f ⁻¹' p.lower = (p.curve f).lower := by
  ext z
  change 0 < p.score (chart f z) ↔ 0 < p.radial f / (4*p.vertical f)*‖z‖^2 +
    (-p.horizontal f / p.vertical f)*z.re + p.score f.base / p.vertical f - z.im
  have hp := h.pos
  rw [← mul_pos_iff_of_pos_right (by positivity : 0 < 4+‖z‖^2),p.equation]
  have he : p.radial f/(4*p.vertical f)*‖z‖^2 + (-p.horizontal f/p.vertical f)*z.re +
      p.score f.base/p.vertical f - z.im =
      (p.radial f*‖z‖^2 - 4*p.horizontal f*z.re + 4*p.score f.base - 4*p.vertical f*z.im) /
        (4*p.vertical f) := by
    field_simp
    ring
  rw [he,div_pos_iff_of_pos_right (by positivity)]

theorem based_score (f : Frame) (a : ℝ) (z : ℂ) :
    chart f z ∈ (based f a).lower ↔ z ∈ Strong.Hinge.arc (axis 0) a := by
  change 0 < f.score a (chart f z) ↔ _
  rw [chart_score,lower_iff,mul_pos_iff_of_pos_left (by positivity)]

end Support

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
