module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed.Limit

/-! A composite leg from one window is compared with the sums of that window and a second one. Its deficit vanishes at the first window, hence the one-sided slope gives the mixed near mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed

theorem mixed_ge {A B Jaa Jab Jbb c n : ℝ} (hc : 0 < c) (hB : 0 < B)
    (h : ∀ t : ℝ, 0 ≤ t →
      (Jbb+2*t*Jab+t^2*Jaa)*(c*B)^2 - 2*(B+t*A)*(c*B)*(c*Jbb+t*n) + (B+t*A)^2*(c^2*Jbb) ≤ 0) :
    c*Jab ≤ n := by
  have hs := slope (u := 2*c*B^2*(c*Jab-n))
    (v := Jaa*(c*B)^2 - 2*A*(c*B)*n + A^2*(c^2*Jbb)) fun t ht => by
      refine le_trans (le_of_eq ?_) (h t ht)
      ring
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hs (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed
end
