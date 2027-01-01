module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Layer

/-! Compute an individual contact correction on the real axis before multiplying it by a graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Finset Translation.Vacuum
open scoped Classical

variable {I X : Type} {G : Gas I} {a : I → ℝ} {t s : Finset I} {rank : I → ℕ}
    {U : I → Finset X} {N : X → Finset X} {d : I → ℕ} {B : ℝ}

def adjustment (G : Gas I) (a : I → ℝ) (t : Finset I) :=
  Real.exp (-Gas.difference (G.pressure a) t) - 1

theorem real_correction (h : Local G s U N d B (fun i => (a i : ℂ)))
    (hr : Set.InjOn rank ↑s) (ht : t ⊆ s) :
    correction G rank (fun i => (a i : ℂ)) t = (adjustment G a t : ℂ) := by
  have hs : G.Small a (fee U d (fun i => (a i:ℂ))) s :=
    h.reserve.small.mono fun i _ => by simp
  unfold correction adjustment
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg]
  refine congrArg (fun v => Complex.exp (-v) - 1) ?_
  unfold Gas.difference
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun v hv => ?_
  have hsub := (mem_powerset.mp hv).trans ht
  rw [Logarithm.agreement (hr.mono (coe_subset.mpr hsub)) (hs.restrict hsub)]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
