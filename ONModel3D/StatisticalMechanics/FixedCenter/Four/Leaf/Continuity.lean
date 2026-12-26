module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Parameter
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Relative

/-! Joint continuity under arbitrary continuous changes of fixed data,
biases, time and observed radii. Nonnegativity is only required at the
point in question, so zero terminal couplings are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable {X : Type*} [TopologicalSpace X] {x : X}
  {α T : X → Side E → ℝ} {s : X → ℝ} {t : X → E → ℝ}

structure RegularAt (α : X → Side E → ℝ) (t : X → E → ℝ) (s : X → ℝ)
    (T : X → Side E → ℝ) (x : X) : Prop where
  first : ContinuousAt α x
  shift : ContinuousAt t x
  time : ContinuousAt s x
  radius : ContinuousAt T x
  nonneg : 0 ≤ α x
  pos : 0 < s x
  inside : Pos (T x)

namespace RegularAt

variable (h : RegularAt α t s T x)
include h

theorem zero : RegularAt α (fun _ => 0) s T x :=
  ⟨h.first, continuousAt_const, h.time, h.radius, h.nonneg, h.pos, h.inside⟩

theorem coupling : ContinuousAt (fun y => strength (α y) (s y) (T y)) x := by
  refine continuousAt_pi.mpr fun a => ?_
  have hr := (continuous_apply a.1).continuousAt.comp h.radius
  unfold strength
  split
  · exact ((continuous_apply a.1).continuousAt.comp h.first).mul hr
  · exact hr.div h.time h.pos.ne'

theorem angle : ContinuousAt (fun y => bias (t y)) x := by
  refine continuousAt_pi.mpr fun a => ?_
  unfold bias
  split
  · exact (continuous_apply a.1.1).continuousAt.comp h.shift
  · exact continuousAt_const

theorem strength_pos (a : Bond E) : 0 ≤ strength (α x) (s x) (T x) a :=
  strength_nonneg h.nonneg h.pos h.inside.nonneg a

variable [Fintype V] [Fintype E]

theorem potential (u v : E → V) :
    ContinuousAt (fun y => logZ u v (α y) (t y) (s y) (T y)) x :=
  continuousAt_F _ _ h.coupling h.angle h.strength_pos

theorem pressure (u v : E → V) :
    ContinuousAt (fun y => gain u v (α y) (t y) (s y) (T y)) x :=
  continuousAt_tableGain _ _ h.coupling h.angle h.strength_pos

omit [Fintype E] in
theorem radial (i : Side E) :
    ContinuousAt (fun y => logRadial (α y i) (s y) (T y i)) x := by
  have hr := (continuous_apply i).continuousAt.comp h.radius
  have ha := (continuous_apply i).continuousAt.comp h.first
  have hs := h.time
  have hp := h.pos
  have hq := h.inside i
  refine (((hr.div hs hp.ne').log (div_pos hq hp).ne').sub ?_).sub ?_
  · exact ((hr.pow 2).add continuousAt_const).div (continuousAt_const.mul hs)
      (mul_pos zero_lt_two hp).ne'
  · exact (hs.mul (ha.pow 2)).div_const _

theorem density_cont (u v : E → V) :
    ContinuousAt (fun y => density u v (α y) (t y) (s y) (T y)) x :=
  by
    have hf : Continuous (fun p : Side E → ℝ => ∑ i, p i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have hg : ContinuousAt (fun y i => logRadial (α y i) (s y) (T y i)) x :=
      continuousAt_pi.mpr h.radial
    exact ((hf.continuousAt.comp hg).add (h.potential u v)).rexp

variable [DecidableEq V] [DecidableEq E]

theorem K_cont (u v : E → V) (i : Side E) :
    ContinuousAt (fun y => K u v (α y) (t y) (s y) (T y) i) x :=
  continuousAt_mean _ _ _ h.coupling h.angle h.strength_pos

theorem C_cont (u v : E → V) (i : Side E) :
    ContinuousAt (fun y => C u v (α y) (t y) (s y) (T y) i) x :=
  continuousAt_mean _ _ _ h.coupling h.angle h.strength_pos

theorem response_cont (u v : E → V) (i : Side E) (a : Bond E) :
    ContinuousAt (fun y => response u v (α y) (t y) (s y) (T y) i a) x :=
  continuousAt_cov _ _ _ _ h.coupling h.angle h.strength_pos

theorem terminal_cont (u v : E → V) (i : Side E) :
    ContinuousAt (fun y => terminal u v (α y) (t y) (s y) (T y) i) x :=
  (h.K_cont u v i).sub (h.zero.K_cont u v i)

theorem central_cont (u v : E → V) (i : Side E) :
    ContinuousAt (fun y => central u v (α y) (t y) (s y) (T y) i) x :=
  (h.C_cont u v i).sub (h.zero.C_cont u v i)

end RegularAt

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
