module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Reading

/-! The normalized thermal response retains an arbitrary finite set of
positive-direction bonds. Each unoriented nearest-neighbour bond occurs once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open PhaseDiagram Synchronous

def mean (X : Reading) (β : ℝ) : ℝ := E (XY.freeState β) X

def raw (X : Reading) (β : ℝ) (B : Finset LatticeBond) : ℝ :=
  ∑ e ∈ B, cov (XY.freeState β) X (bondValue 2 e)

def rate (X : Reading) (β : ℝ) (B : Finset LatticeBond) : ℝ := raw X β B / mean X β

theorem rate_eq_sum (X : Reading) (β : ℝ) (B : Finset LatticeBond) :
    rate X β B = ∑ e ∈ B, cov (XY.freeState β) X (bondValue 2 e) / mean X β := by
  rw [rate, raw, Finset.sum_div]

theorem raw_add (X Y : Reading) (β : ℝ) (B : Finset LatticeBond) :
    raw (X + Y) β B = raw X β B + raw Y β B := by
  rw [raw, raw, raw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [cov, add_mul, map_add]
  exact add_sub_add_comm ..

theorem raw_smul (c : ℝ) (X : Reading) (β : ℝ) (B : Finset LatticeBond) :
    raw (c • X) β B = c * raw X β B := by
  rw [raw, raw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [cov, smul_mul_assoc, map_smul, smul_eq_mul, mul_sub, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
end
