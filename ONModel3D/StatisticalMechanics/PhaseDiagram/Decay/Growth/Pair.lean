module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Select
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Radius

/-! Two elementary consequences of the exchange for one double label and two
ordinary ones, large-charge/tensorhardy.md and twoplane/average.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem le_of_sqrt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : √a ≤ √b + √c) : a ≤ 2 * b + 2 * c := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg a) h 2
  rw [Real.sq_sqrt ha] at hs
  nlinarith [Real.sq_sqrt hb,Real.sq_sqrt hc,sq_nonneg (√b - √c)]

theorem triple_comm (x u v : Site) : triple i j ν x u v = triple i j ν x v u := by
  unfold triple
  rw [Multiset.pair_comm u v]

theorem Profile.triple_nonneg (p : Profile i j ν) (x u v : Site) : 0 ≤ triple i j ν x u v :=
  p.nonneg _ _

theorem Profile.charge_nonneg (p : Profile i j ν) (x : Site) : 0 ≤ charge i j 1 ν x := by
  simpa only [p.one,sub_zero] using p.nonneg {0} {x}

/-- The four-label bound without auxiliary labels. -/
theorem Exchange.triple_le (e : Exchange i j ν) (p : Profile i j ν) (x u v : Site) :
    triple i j ν x u v ≤ 4 * (charge i j 1 ν (u - x) * charge i j 1 ν (v - x)) := by
  have h : √(triple i j ν x u v * table i j ν 0 0) ≤
      √(table i j ν {x} {u} * table i j ν {x} {v}) +
      √(table i j ν {x} {v} * table i j ν {x} {u}) := e.cross 0 0 x x u v
  have hu := p.charge_nonneg (u - x)
  have hv := p.charge_nonneg (v - x)
  rw [p.empty,mul_one,p.one,p.one] at h
  have := le_of_sqrt (p.triple_nonneg x u v) (mul_nonneg hu hv) (mul_nonneg hv hu) h
  linarith

/-- The triangle inequality for a third label of the same sign. -/
theorem Exchange.triangle (e : Exchange i j ν) (p : Profile i j ν) (x u v y : Site) :
    charge i j 1 ν (y - x) * triple i j ν x u v ≤
      2 * (charge i j 1 ν (v - x) * triple i j ν x u y) +
      2 * (charge i j 1 ν (u - x) * triple i j ν x v y) := by
  have h : √(table i j ν {u,v} {x,x} * table i j ν {y} {x}) ≤
      √(table i j ν {u,y} {x,x} * table i j ν {v} {x}) +
      √(table i j ν {v,y} {x,x} * table i j ν {u} {x}) := e.slide 0 {x} u v x y
  have ho (z : Site) : table i j ν {z} {x} = charge i j 1 ν (z - x) := by rw [p.flip,p.one]
  have ht (z w : Site) : table i j ν {z,w} {x,x} = triple i j ν x z w := by rw [p.flip,triple]
  simp only [ho,ht] at h
  have hc := p.charge_nonneg
  have hn := p.triple_nonneg x
  have := le_of_sqrt (mul_nonneg (hn _ _) (hc _)) (mul_nonneg (hn _ _) (hc _))
    (mul_nonneg (hn _ _) (hc _)) h
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
