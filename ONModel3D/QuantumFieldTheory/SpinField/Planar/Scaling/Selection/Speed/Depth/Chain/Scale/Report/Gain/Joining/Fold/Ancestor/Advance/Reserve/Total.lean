module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose the small growth rate after the decay rate is fixed, uniformly in the box and test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve

open Real

theorem total (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ γ > (0:ℝ), ∃ ρ > (0:ℝ), ∀ {K : ℝ}, 1 ≤ K → ∀ a : ℕ,
    ∃ C > (0:ℝ), ∃ d : ℕ, ∀ {t M : ℕ} {D : ℝ}, t ≤ M → 0 < D →
    let B := cost (price K γ a M t)
    let δ := exp (-(c*t))
    bill k t (2*crossPrice (B*δ) B (B*D) (B*D*δ)) (4*B+1) B (B*D*δ) B (B*D*δ) B ≤
      D*(C*(1+M:ℝ)^d*exp (-(ρ*t))) := by
  obtain ⟨γ,hγ,ρ,hρ,h⟩ := Payment.total k hc
  refine ⟨γ/5,by positivity,ρ,hρ,?_⟩
  intro K hK a
  have hB := hK.trans (le_cost hK)
  obtain ⟨C,hC,d,hd⟩ := h hB (a*5)
  refine ⟨C,hC,d,?_⟩
  intro t M D ht hD B δ
  have he : B = cost K*(1+(M:ℝ))^(a*5)*exp (γ*t) := by
    unfold B price cost
    rw [mul_pow,mul_pow,← pow_mul,← exp_natCast_mul]
    rw [show (↑(5:ℕ):ℝ)*(γ/5*t) = γ*t by push_cast; ring]
    ring
  rw [he,mul_comm D]
  exact hd ht hD

theorem half_window {t z r : ℕ} (ht : 3 ≤ t) (hz : z ≤ 1) (hr : t ≤ r+z) :
    0 < t/2 ∧ z+t/2 ≤ r ∧ (t:ℝ) ≤ 3*↑(t/2) := by
  refine ⟨by omega,by omega,?_⟩
  exact_mod_cast (show t ≤ 3*(t/2) by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
