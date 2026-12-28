module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Zero.Integrable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Small

/-!
# From sector vanishing to a small true response

The response already includes the cell intensity. The prediction in
template units therefore applies to `responseTemplate Y`. The argument
uses the local initial estimate alone and needs neither a reference
observable nor a nonzero continuum stress normalization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction Filter
open scoped Topology

variable {c : Part} {p : ℝ}

variable {Y : ℕ → Observable}

theorem ZeroAt.small (hz : ZeroAt c p) (hp : 3 < p)
    (hc : PredictionComparison (Admissible c)) (hy : TrueResponse c Y) :
    Response.Small c (responseTemplate Y) := by
  refine ⟨hy.normalized, fun ρ hρ => ⟨(hy.support ρ hρ).mono
    (fun _ hn => responseTemplate_dependsOn hn), ?_⟩⟩
  obtain ⟨_, _, _, _, _, hh, ht, hA, hb, hY, ⟨_, _, hG, hstart⟩, _⟩ := hy
  exact hh.tendsto_prediction (Y := responseTemplate Y) (half_pos (sub_pos.mpr hp))
    (hz.local_estimate hp hc hh ht hA hb hY hG hstart ρ hρ)

/-- Vanishing above degree three in just one sector forces the true
response in that sector to vanish at every positive physical radius. -/
theorem small_of_zero (hp : 3 < p)
    (hz : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree p →
      Tendsto (fun j => prediction (Z.X j) (n j)) atTop (𝓝 0))
    (ht : Current.BoundedTwist) (hy : TrueResponse c Y) :
    Response.Small c (responseTemplate Y) :=
  ZeroAt.small hz hp ((predictionComparison ht).admissible c) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
