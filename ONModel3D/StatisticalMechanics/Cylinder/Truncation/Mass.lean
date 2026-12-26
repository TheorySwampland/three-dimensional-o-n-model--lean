module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Product

/-! The mixed mass decreases on adding Fourier pairs, so the omitted mass is a factor at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open Mehler (Label)
open Restriction (H)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} {ρ β : ℝ}
  {g : H N} {x : Rotor.Field N} {τ : Momentum → ℂ}

theorem affinity_le {X : Type} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ}
    (ha : (∫ x, a x ^ 2 ∂μ) = 1) (hb : (∫ x, b x ^ 2 ∂μ) = 1) :
    (∫ x, a x * b x ∂μ) ≤ 1 := by
  have hi : Integrable (fun x => a x ^ 2) μ := by
    by_contra hn
    exact one_ne_zero (ha.symm.trans (integral_undef hn))
  have hj : Integrable (fun x => b x ^ 2) μ := by
    by_contra hn
    exact one_ne_zero (hb.symm.trans (integral_undef hn))
  by_cases hk : Integrable (fun x => a x * b x) μ
  · have h := integral_mono (hk.const_mul (2:ℝ)) (hi.add hj)
      (fun x => show 2 * (a x * b x) ≤ a x ^ 2 + b x ^ 2 by
        nlinarith only [sq_nonneg (a x - b x)])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add hi hj, ha, hb] at h
    linarith
  rw [integral_undef hk]
  exact zero_le_one

theorem cross_le (N : ℕ+) (S : Finset Label) (hr : 0 < r) (hR : 0 < R) :
    cross N S r R ≤ 1 :=
  affinity_le (Ratio.integral_square N S hr) (Ratio.integral_square N S hR)

theorem cross_nonneg (N : ℕ+) (S : Finset Label) (hr : 0 < r) (hR : 0 < R) :
    0 ≤ cross N S r R :=
  integral_nonneg fun z => (mul_pos (Ratio.field_pos hr z) (Ratio.field_pos hR z)).le

theorem cross_anti (N : ℕ+) (hr : 0 < r) (hR : 0 < R) :
    Antitone (fun S : Finset Label => cross N S r R) := by
  classical
  intro S T h
  have he : cross N T r R = cross N (T \ S) r R * cross N S r R := by
    simp only [cross, Ratio.mixed]
    exact (Finset.prod_sdiff h).symm
  change cross N T r R ≤ _
  rw [he]
  exact mul_le_of_le_one_left (cross_nonneg N S hr hR) (cross_le N _ hr hR)

theorem tail_bound (N : ℕ+) (S : Finset Label) (hr : 0 < r) (hR : 0 < R)
    (hM : r+R = 2*M) :
    0 < cross N S r R ∧ tail N S r R ≤ 1 := by
  let c := Real.exp (Shape.d N * (Shape.B M - (Shape.B r + Shape.B R) / 2))
  have hc : 0 < c := Real.exp_pos _
  have he : c ≤ cross N S r R :=
    le_of_tendsto (Ratio.mass_limit N hr hR hM)
      ((eventually_ge_atTop S).mono fun T hT => cross_anti N hr hR hT)
  have hs := hc.trans_le he
  refine ⟨hs, ?_⟩
  rw [tail, show (r+R)/2 = M by omega, div_le_one hs]
  exact he

theorem tail_one (N : ℕ+) (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) :
    Tendsto (fun S : Finset Label => tail N S r R) atTop (𝓝 1) := by
  simp only [tail, show (r+R)/2 = M by omega]
  have h := Ratio.mass_limit N hr hR hM
  let c := Real.exp (Shape.d N * (Shape.B M - (Shape.B r + Shape.B R) / 2))
  have h' : Tendsto (fun _ : Finset Label => c) atTop (𝓝 c) := tendsto_const_nhds
  simpa only [c, div_self (Real.exp_pos _).ne', cross] using! h'.div h (Real.exp_pos _).ne'

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
