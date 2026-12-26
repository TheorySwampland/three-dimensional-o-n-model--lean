module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Late

/-! Apply the one-site inequality at the first coordinate of a successful visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

namespace Field

variable (B : Field V)

variable (D : Data (Vertex T) C) (ω : Tape T R) (i : Slot T R)

def error (z : Sample T C) :=
  (V.stop ω i).indicator (fun z => D.mag (V.place i) z *
    (V.Y (V.plan.site i) z - V.center ω i z) * B.w ω (start i 0) z) z

def line (K : ℝ) (z : Sample T C) :=
  (V.stop ω i).indicator (fun z => K / (V.price i / 8) * V.charge ω i z +
      V.price i / 8 * (D.two (V.place i) (V.place i) z * B.w' ω (start i 0) z ^ 2)) z

variable {D ω i}

theorem tame_error (hV : V.Valid) (hD : D.Valid) : Tame (B.error D ω i) :=
  (((hD.tame_mag _).mul ((Test.Valid.tame_Y V _).sub (hV.coefficient ω i))).mul
    ((B.adm ω).smooth _).tame).indicator (hV.measurable ω i)

theorem tame_line (hV : V.Valid) (hD : D.Valid) (K : ℝ) : Tame (B.line D ω i K) :=
  (((hV.bill ω i).const_mul _).add (((hD.tame_two _ _).mul
    (((B.adm ω).smooth _).tame'.pow 2)).const_mul _)).indicator (hV.measurable ω i)

theorem local_le (hV : V.Valid) (hE : V.Estimate D h K) :
    ∫ z, B.error D ω i z ∂D.law ≤ ∫ z, B.line D ω i K z ∂D.law := by
  refine (le_abs_self _).trans (hE.visit ω i _ _ _ ((B.adm ω).smooth (start i 0))
    ((B.adm ω).smooth' (start i 0)) ?_ _ (div_pos (hV.positive i) (by norm_num)))
  intro z _hz z' hr hy
  refine (B.adm ω).known (start i 0) z z' ?_
  intro κ hk
  rcases Finset.mem_insert.mp hk with rfl | hp
  · exact hy
  · exact hr κ.1 (Test.Valid.first_past V hp) κ.2

theorem gradient_tame (hV : V.Valid) : Tame (V.gradient ω d) :=
  ((Test.Valid.smooth_base V ((V.scheme ω).coord d)).add
    (Smooth.sum Finset.univ (fun i _ => hV.smooth_applied ω d i))).tame'

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
