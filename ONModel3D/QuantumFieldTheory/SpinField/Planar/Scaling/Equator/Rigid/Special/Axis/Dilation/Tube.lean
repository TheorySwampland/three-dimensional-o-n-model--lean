module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Future
public import UniqueCFT.Conformal.Modular.Table.Translation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Three future axes of a physical vacuum whose sum is the unit of time.
Every point is a real combination of the three axes. Their common imaginary
time is the heat semigroup of the time translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Modular.Inclusion (Ground)
open Complex Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E}

/-- The unit of time in the null coordinates. -/
def unit : Point := (-1,0,1)

namespace Axes

def first : Point := (0,0,1/2)
def second : Point := (-1/4,1/4,1/4)
def third : Point := (-3/4,-1/4,1/4)

def point (a b c : ℝ) : Point := a • first + (b • second + c • third)

theorem point_eq (a b c : ℝ) :
    point a b c = (-b/4-3*c/4, b/4-c/4, a/2+b/4+c/4) := by
  simp only [point, first, second, third]
  ext <;> simp <;> ring

theorem point_add (a b c r s t : ℝ) :
    point a b c + point r s t = point (a+r) (b+s) (c+t) := by
  simp only [point, add_smul]
  abel

theorem point_diag (s : ℝ) : point s s s = s • unit := by
  rw [point_eq, unit]
  ext <;> simp <;> ring

theorem onto (p : Point) : ∃ a b c : ℝ, point a b c = p := by
  refine ⟨2*p.2.2 - p.2.1 + p.1, 3*p.2.1 - p.1, -(p.1+p.2.1), ?_⟩
  rw [point_eq]
  ext <;> simp <;> ring

theorem continuous_point : Continuous (fun y : ℝ × ℝ × ℝ => point y.1 y.2.1 y.2.2) := by
  unfold point
  fun_prop

/-- Any open neighborhood contains a nondegenerate real edge box. -/
theorem box {Q : Point → Prop} {x : Point} (h : ∀ᶠ y in 𝓝 x, Q y) :
    ∃ a b c d : ℝ, 0 < d ∧ ∀ r s t : ℝ, |r-a| < d → |s-b| < d → |t-c| < d →
      Q (point r s t) := by
  obtain ⟨a, b, c, rfl⟩ := onto x
  have he := (continuous_point.tendsto (a,b,c)).eventually h
  obtain ⟨d, hd, hbox⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨a, b, c, d, hd, fun r s t hr hs ht => hbox (show (r,s,t) ∈ Metric.ball (a,b,c) d from ?_)⟩
  simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hr ⟨hs,ht⟩

end Axes

namespace Space

variable (h : Space G T R)

include h

theorem future_first : Future T Axes.first := by
  have hf := (h.future_null 0).smul (show (0:ℝ) < 1/2 by norm_num)
  convert hf using 1
  simp only [rotate_apply, ofSpaceTime, Axes.first, Real.cos_zero, Real.sin_zero]
  ext <;> norm_num

theorem future_second : Future T Axes.second := by
  have hf := (h.future_null (Real.pi/2)).smul (show (0:ℝ) < 1/2 by norm_num)
  convert hf using 1
  simp only [rotate_apply, ofSpaceTime, Axes.second, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext <;> norm_num

theorem future_third : Future T Axes.third := by
  have hf := (h.future_minus.add (h.future_null (-(Real.pi/2)))).smul (show (0:ℝ) < 1/2 by norm_num)
  convert hf using 1
  simp only [rotate_apply, ofSpaceTime, Axes.third, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext <;> norm_num

/-- The continued time translation. -/
def clock : TubeAxis E := h.future_time.choose

theorem clock_continues : Continues h.clock (along T unit) := h.future_time.choose_spec

/-- Heat of the physical vacuum. -/
def heat : Heat (along T unit) := h.clock_continues.heat

def axis₁ : TubeAxis E := h.future_first.choose
def axis₂ : TubeAxis E := h.future_second.choose
def axis₃ : TubeAxis E := h.future_third.choose

theorem axis₁_real (s : ℝ) : h.axis₁.act s = T.op (s • Axes.first) := h.future_first.choose_spec s
theorem axis₂_real (s : ℝ) : h.axis₂.act s = T.op (s • Axes.second) := h.future_second.choose_spec s
theorem axis₃_real (s : ℝ) : h.axis₃.act s = T.op (s • Axes.third) := h.future_third.choose_spec s

theorem axes_real (a b c : ℝ) (x : E) :
    h.axis₁.act a (h.axis₂.act b (h.axis₃.act c x)) = T.op (Axes.point a b c) x := by
  rw [axis₁_real, axis₂_real, axis₃_real, Axes.point, T.add, T.add]
  rfl

/-- The common imaginary time of the three axes is the heat. -/
def tube : Tube h.heat 1 where
  first := h.axis₁
  second := h.axis₂
  third := h.axis₃
  diagonal u hu _ x := by
    rw [one_mul, show h.heat.T u x = h.clock.act (vertical u) x from rfl]
    refine (h.axis₁.product (h.axis₂.product (h.axis₃.upper x))).unique (h.clock.upper x)
      (fun t => ?_) (by simpa using hu.le)
    rw [h.axes_real, Axes.point_diag, h.clock_continues]
    rfl

theorem orbit_real (x : E) (z r s t : ℝ) :
    h.tube.orbit x z r s t = T.op (Axes.point (r+z) (s+z) (t+z)) x := by
  change h.axis₁.act r (h.axis₂.act s (h.axis₃.act t ((along T unit).U (1*z) x))) = _
  rw [h.axes_real, along_apply, one_mul, ← Axes.point_diag, ← Axes.point_add, T.add]
  rfl

theorem heat_vacuum {t : ℝ} (ht : 0 ≤ t) : h.heat.T t G.vacuum = G.vacuum :=
  h.clock_continues.fixed (fun _ => h.fixed _) (by simpa using ht)

theorem heat_translation {t : ℝ} (ht : 0 ≤ t) (p : Point) (x : E) :
    h.heat.T t (T.op p x) = T.op p (h.heat.T t x) := by
  have hz : 0 ≤ (vertical t).im := by simpa using ht
  have hn (y : E) : ‖T.op p y‖ ≤ ‖y‖ :=
    ((T.iso p).norm_map_of_map_zero (map_zero _) y).le
  refine ((h.clock.upper (T.op p x)).mono (hn x)).unique ((h.clock.upper x).map (T.op p) hn)
    (fun r => ?_) hz
  rw [h.clock_continues, along_apply, along_apply]
  have hc := T.add (r • unit) p
  rw [add_comm, T.add] at hc
  exact (DFunLike.congr_fun hc x).symm

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
