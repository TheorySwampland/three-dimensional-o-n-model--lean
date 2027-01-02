module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Instrument
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one source seminorm independently of the mesh depth.
Its fee includes the spatial exponential and the singleton storage weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual

open Reference Reference.Tuning
open Filter
open Reference.Intermediate (stop)
open scoped Topology Classical

open Real (exp)
variable {χ : Atlas.Resolution} {I : Type} [Fintype I]
    {a : Schedule} {P : Prefix a}
    {H C δ ε τ D r B K s e : ℝ} {k : ℕ}

def amplitude (k : ℕ) (D τ ε : ℝ) :=
  exp (2*τ) * (exp (4*k:ℝ)*D * ε)

theorem amplitude_nonneg (k : ℕ) (τ : ℝ) (hd : 0 ≤ D) (he : 0 ≤ ε) :
    0 ≤ amplitude k D τ ε := by
  unfold amplitude
  positivity

structure Accuracy (O : Atlas.Instrument χ I) (P : Prefix a)
    (H C δ : ℝ) (k : ℕ) (D τ ε : ℝ) : Prop where
  positive : 0 < ε
  response : Response.price C δ * amplitude k D τ ε ≤ 1 * a.ε
  coefficient : Location.coefficient I O.B H C δ (amplitude k D τ ε) ≤ a.D
  initial : amplitude k D τ ε ≤ (P.C-1)*a.ε

theorem accuracy (O : Atlas.Instrument χ I) (P : Prefix a) (H C δ : ℝ) (k : ℕ)
    (D τ : ℝ) (hc : 2 ≤ P.C) (hD : 0 < a.D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Accuracy O P H C δ k D τ ε := by
  have ht : Tendsto (fun ε => amplitude k D τ ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [amplitude,mul_zero] using (h.const_mul (exp (4*k:ℝ)*D)).const_mul (exp (2*τ))
  have h₀ := ht.const_mul (Response.price C δ)
  have h₁ := ((h₀.const_mul H).const_mul O.B).const_mul (Fintype.card I:ℝ)
  simp only [mul_zero] at h₀ h₁
  have ha := P.amplitude
  filter_upwards [self_mem_nhdsWithin,h₀.eventually_le_const (by positivity : 0 < 1*a.ε),
    h₁.eventually_le_const hD,ht.eventually_le_const
      (mul_pos (by linarith : 0 < P.C-1) ha)] with ε hε h₀ h₁ h₂
  exact ⟨hε,h₀,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
