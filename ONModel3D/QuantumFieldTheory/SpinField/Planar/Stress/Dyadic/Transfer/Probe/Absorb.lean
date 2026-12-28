module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Regime

/-! Combining the fourth-root comparison error with the Gaussian
cutoff error before integrating the two marked probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Scaling Filter Mesh
open scoped Topology

variable {l : Filter (ℝ × ℕ)} {A β C h M : ℝ}
    {ν : Grid.Law} {z : Spacing → Spacing}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ}

theorem fourth_tail (hC : 0 < C) (q : ℕ) (hh : 0 < h) (hM : 1 ≤ M) :
    C * h⁻¹^q *
      (Real.sqrt (Real.sqrt (Real.exp (-(β*M)))) + Real.exp (-(M^2/4))) ≤
    (2*C) * (h ^ (-(q:ℝ)) * Real.exp (-(min (β/4) (1/4) * M))) := by
  have hm := zero_le_one.trans hM
  let c := min (β/4) (1/4)
  have hu : Real.sqrt (Real.sqrt (Real.exp (-(β*M)))) ≤ Real.exp (-(c*M)) := by
    rw [← Real.exp_half, ← Real.exp_half, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (show c ≤ β/4 from min_le_left _ _) hm]
  have hv : Real.exp (-(M^2/4)) ≤ Real.exp (-(c*M)) := by
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (show c ≤ 1/4 from min_le_right _ _) hm,
      mul_le_mul_of_nonneg_right hM hm]
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv)
    (show 0 ≤ C * h⁻¹^q by positivity)).trans_eq ?_
  rw [Real.rpow_neg hh.le, Real.rpow_natCast, inv_pow]
  unfold c
  ring

theorem Regime.pairTail (s : Regime l) (hA : 0 ≤ A)
    (he : ∀ u : Test, ∃ (R : Local.Region u) (β C : ℝ) (q : ℕ), 0 < β ∧ 0 < C ∧
      ∀ᶠ t in l, PairBound R ν z W H k A t.1 t.2
        (C * t.1⁻¹^q * (Real.sqrt (Real.sqrt (Real.exp (-(β * depth A t.1)))) +
          Real.exp (-(depth A t.1 ^ 2 / 4))))) :
    PairTail ν z W H k A l := by
  intro u
  obtain ⟨R,β,C,q,hβ,hC,hb⟩ := he u
  refine ⟨R,min (β/4) (1/4),2*C,q,by positivity,by positivity,?_⟩
  filter_upwards [hb,s.physical.eventually Coarse.positive,
    s.physical.eventually (Coarse.depth_large hA)] with t ht hh hd x hx y hy
  exact (ht x hx y hy).trans (fourth_tail hC q hh hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
