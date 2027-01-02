module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Dyadic

/-! Choose the threshold after fixing the exponent. The spare factor at each root pays for simultaneous comparison of disjoint boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Filter Real
open scoped Topology

variable {b D ε γ c C T α₀ A B K η H : ℝ} {p j n : ℕ}

structure Reserve (T D η A B C K c γ : ℝ) (p : ℕ) (n : ℕ) (H α₀ : ℝ) : Prop where
  scale : 4 ≤ T
  pos : 0 < α₀
  unit : α₀ ≤ 1
  steep : 0 ≤ H
  loose : η < exp (-H)
  first : K*exp (-(c*H^γ)) ≤ α₀^2
  open_gap : 16*(2:ℝ)^n ≤ T
  damp : C*(Real.sqrt η + ((2:ℝ)⁻¹ ^ p)^n) ≤ α₀^4
  transfer : 2*B*(2/T)^p ≤ α₀
  residual : 4*B*α₀ ≤ 1
  root : A*α₀ ≤ T^(-D)

theorem reserve (hc : 0 ≤ C) (hγ : 0 < γ) (hc' : 0 < c)
    (hd : 0 < D) (he : 0 < ε) (hp : (D+1)*4 < p) (A K : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∃ n H α₀, Reserve T D (exp (-(T^ε))) A B C K c γ p n H α₀ := by
  filter_upwards [initial_cost he hγ hc' K (D+1),dyadic_cost hc he hp,
    scaled_cost (by linarith only [hd,hp] : D+1 < p) (2*B) 2,
    (tendsto_rpow_atTop (by positivity : 0 < D+1)).eventually_ge_atTop (4*B),
    eventually_ge_atTop A,eventually_ge_atTop (4:ℝ)] with T h₀ h₁ h₂ h₃ ha ht
  obtain ⟨n,hn,h₁⟩ := h₁
  have hT : 0 < T := by linarith only [ht]
  have hv : 0 < T^ε := by positivity
  refine ⟨n,T^ε/2,T^(-(D+1)),ht,by positivity,?_,by positivity,
    Real.exp_lt_exp.mpr (neg_lt_neg (half_lt_self hv)),h₀,hn,h₁,h₂,?_,?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [ht]) (by linarith only [hd])
  · rw [Real.rpow_neg hT.le,← div_eq_mul_inv,div_le_one (by positivity)]
    exact h₃
  · refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ T^(-(D+1)))).trans_eq ?_
    nth_rw 1 [← Real.rpow_one T]
    rw [← Real.rpow_add hT,show 1 + -(D+1) = -D by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
