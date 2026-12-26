module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Scalar
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Continuity

/-! A general subset of terminal counts on a snapshot, specialized to a single side for the paid tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count

open Finset MeasureTheory
open Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  (G : Graph N V E) {B L K D s : ℝ} {t : E → ℝ}
  {ν : Measure (Snapshot N V E)}

def block (G : Graph N V E) (t : E → ℝ) (s B : ℝ) (x : Snapshot N V E)
    (S : Finset (Side E)) :=
  Crossing.tail G.u G.v (fun j => G.amp x.1 true j * G.T x.1 s x.2 true j)
    (fun a => G.T x.1 s x.2 true a / s) t S B

def tail (G : Graph N V E) (t : E → ℝ) (s B : ℝ) (x : Snapshot N V E) (i : Side E) :=
  block G t s B x {i}

theorem nonneg_block (t : E → ℝ) (hs : 0 < s) (B : ℝ)
    (x : Snapshot N V E) (S : Finset (Side E)) : 0 ≤ block G t s B x S :=
  Crossing.nonneg G.u G.v (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ => div_nonneg (norm_nonneg _) hs.le) t S B

theorem nonneg_tail (t : E → ℝ) (hs : 0 < s) (B : ℝ)
    (x : Snapshot N V E) (i : Side E) : 0 ≤ tail G t s B x i :=
  nonneg_block G t hs B x {i}

theorem measurable_block (t : E → ℝ) (s B : ℝ) (S : Finset (Side E)) :
    Measurable (fun x => block G t s B x S) := by
  have hm := (Terminal.continuous_amplitude G).mul (Terminal.continuous_radius G s)
  have hc : Continuous (fun x : Snapshot N V E => fun a => G.T x.1 s x.2 true a / s) :=
    continuous_pi fun i => ((continuous_apply i).comp (Terminal.continuous_radius G s)).div_const s
  exact Crossing.measurable_tail G.u G.v hm.measurable hc.measurable measurable_const S B

theorem measurable_tail (t : E → ℝ) (s B : ℝ) (i : Side E) :
    Measurable (fun x => tail G t s B x i) :=
  measurable_block G t s B {i}

theorem integrable_tail (hs : 0 < s)
    (hi : Integrable (fun x => ∑ j, tail G t s B x j) ν) (i : Side E) :
    Integrable (fun x => tail G t s B x i) ν := by
  refine hi.mono' (measurable_tail G t s B i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (nonneg_tail G t hs B x i)]
  exact single_le_sum (f := tail G t s B x) (fun j _ => nonneg_tail G t hs B x j) (mem_univ i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count
end
