module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Gross

/-! Coefficients at active visits are constant when varying the coordinate currently read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

variable (V : Test T C R m) (ω : Tape T R) (d : Index T R m) (i : Slot T R)

def Test.live : Set (Sample T C) :=
  {z | start i 0 ≤ d ∧ z ∈ (V.scheme ω).act d ∧ z ∈ V.stop ω i}

def Test.applied (z : Sample T C) :=
  V.multiplier ω i * (V.live ω d i).indicator
    (fun z => V.Y (V.plan.site i) z ^ 2 - 2 * V.center ω i z * V.Y (V.plan.site i) z) z

def Test.slope (z : Sample T C) :=
  if V.coord i = (V.scheme ω).coord d then
    V.multiplier ω i * (V.live ω d i).indicator
      (fun z => 2 * (V.Y (V.plan.site i) z - V.center ω i z)) z
  else 0

def Test.gradient (z : Sample T C) :=
  (∑ x, if V.axis x = (V.scheme ω).coord d then 2 * V.Y x z else 0) + ∑ j, V.slope ω d j z

variable {V ω d i}

namespace Test.Valid

theorem outside (hV : V.Valid) (hd : start i 0 ≤ d) (hz : z ∈ (V.scheme ω).act d) :
    ((V.scheme ω).coord d).1 ∉ V.past ω i z := by
  intro he
  obtain ⟨j,hj,hu,hp⟩ := mem_past.mp he
  have hs (k) : start j k < d := (start_lt.mpr (Or.inl hj)).trans_le hd
  have hk := prior V hs hp ((V.scheme ω).coord d).2
  rw [hu] at hk
  exact (hV.proper ω).fresh d z hz hk

variable (ω d i z) (t : ℝ)

theorem shift (hV : V.Valid) (hd : start i 0 ≤ d) (hz : z ∈ (V.scheme ω).act d) :
    (Function.update z ((V.scheme ω).coord d) t ∈ V.stop ω i ↔ z ∈ V.stop ω i) ∧
    V.center ω i (Function.update z ((V.scheme ω).coord d) t) = V.center ω i z := by
  have h := hV.known ω i z (Function.update z ((V.scheme ω).coord d) t) fun v hv c =>
    (Function.update_of_ne (show (v,c) ≠ (V.scheme ω).coord d from
      fun he => hV.outside hd hz (congrArg Prod.fst he ▸ hv)) _ _).symm
  exact ⟨h.1.symm,h.2.symm⟩

theorem live_shift (hV : V.Valid) :
    Function.update z ((V.scheme ω).coord d) t ∈ V.live ω d i ↔ z ∈ V.live ω d i := by
  simp only [live,Set.mem_ofPred_eq,(hV.proper ω).act_update]
  exact and_congr_right fun hd => and_congr_right fun hz => (hV.shift (ω:=ω) (d:=d) (i:=i) (z:=z) t hd hz).1

omit [DecidableEq C] in
theorem live_measurable (hV : V.Valid) : MeasurableSet (V.live ω d i) :=
  (MeasurableSet.const _).inter ((hV.measurable_act ω d).inter (hV.measurable ω i))

end Test.Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
