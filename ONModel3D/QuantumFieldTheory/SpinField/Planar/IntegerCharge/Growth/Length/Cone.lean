module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Bound

/-! The aperture threshold depends on the initial intact radius.
After choosing it, the state law and the small-damage estimate
need only hold on the specified family of outer scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian NonGaussian.Long.Profile
open NonGaussian.Long.Cone.State (StateOn survival_on cone_bound_on)

theorem cone {ν : State} (hν : IsFreeBoundaryState betaChi ν) (M₀ : ℕ) :
    ∀ᶠ K : ℝ in atTop, ∀ {η ρ : ℝ} {P : ℕ → Prop}, 0 < η → η < 1/8 → Scope ν η P →
      0 ≤ ρ → ρ < 3 → StateOn ν η M₀ ρ P → Cone ν η K P := by
  obtain ⟨B,hB⟩ := Bridge.Prediction.shrink hν
  obtain ⟨d,hd,hmean⟩ := Height.Local.mean hν
  let M := max M₀ (B*16)
  filter_upwards [eventually_ge_atTop ((M:ℝ)+2),eventually_ge_atTop (17:ℝ)]
    with K hK hK' η ρ P hη hη' hw hρ hρ' hl D L hD _ k₀ hk₀ τ hτ hτ' ξ hξ _
  obtain ⟨r,ha,hr⟩ := hl.mono (le_max_left M₀ (B*16))
  obtain ⟨V,c,A,hV,hc,hc',hA,h⟩ := survival_on hν hw hη hη' hξ hB (le_max_right M₀ (B*16))
    hr Long.Cone.Close.potential_bound
  refine ⟨V,c,hV,hc,hc',fun δ J hδ hsm => ⟨2*A/d,by positivity,?_⟩⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact cone_bound_on hν hw.quiet h ha hξ.le hV hA hη hρ hρ' hτ hτ' hB (le_max_right ..)
    hK hK' hd hmean hD hk₀ hk hδ hsm L J

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
