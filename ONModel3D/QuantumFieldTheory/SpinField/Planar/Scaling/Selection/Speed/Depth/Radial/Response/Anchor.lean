module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Response.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Trap

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Critical Filter MeasureTheory NonGaussian Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Submodule ℝ E} {z : ℝ → E} {Y : ℝ → FieldLaw 2} {Q : FieldLaw 2}
    {b : ℝ → ℝ} {t₀ η β γ s₀ ℓ B C : ℝ}

variable {s t : ℕ → ℝ} {v : E}

private theorem large_reading (hs : Tendsto s atTop atTop)
    (hpos : ∀ n, 0 < b (s n))
    (hz : ∀ᶠ u in atTop, ‖z u‖ ≤ C*(exponential b t₀ η u + error β u))
    (u : ℝ) (h : Tendsto (fun n => (b (s n))⁻¹ • z (s n + u)) atTop (𝓝 v))
    (hv : v ≠ 0) :
    ∀ᶠ n in atTop, ‖v‖/2 * b (s n) ≤ C*(exponential b t₀ η (s n+u) + error β (s n+u)) := by
  filter_upwards [h.norm.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hv))),
    (tendsto_atTop_add_const_right atTop u hs).eventually hz] with n hn hq
  change ‖v‖/2 ≤ ‖(b (s n))⁻¹ • z (s n + u)‖ at hn
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le),
    inv_mul_eq_div,le_div_iff₀ (hpos n)] at hn
  exact hn.trans hq

/-- Moving the peak a fixed distance toward the observation would
force exponential loss if the separation were arbitrarily large. -/
theorem anchored
    (hη : 0 < η) (hb : ∀ u ≥ t₀, 0 ≤ b u) (hB : ∀ u ≥ t₀, b u ≤ B)
    (hβ : 0 < β) (hβ' : β < 1)
    (hC : 0 < C) (hz : ∀ᶠ u in atTop, ‖z u‖ ≤ C*(exponential b t₀ η u + error β u))
    (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (hpos : ∀ n, 0 < b (s n))
    (ha : ∀ n, error β (t n) ≤ exponential b t₀ η (t n))
    (hsource : ∀ n, exponential b t₀ η (t n) ≤ 2*exp (-η*|s n-t n|)*b (s n))
    (hv : v ≠ 0)
    (h : ∀ u : ℕ → ℝ, (∃ R : ℝ, ∀ n, |u n| ≤ R) →
      Tendsto (fun n => (b (s n))⁻¹ • z (s n + u n)) atTop (𝓝 v)) :
    ∃ R > (0:ℝ), ∀ᶠ n in atTop, |s n-t n| ≤ R := by
  obtain ⟨R,hR,L,hL⟩ := trap_error hη hb hB hC (half_pos (norm_pos_iff.mpr hv)) hβ hβ'
  have hu (r : ℝ) := large_reading hs hpos hz r (h (fun _ => r) ⟨|r|,fun _ => le_rfl⟩) hv
  refine ⟨R,hR,?_⟩
  filter_upwards [hs.eventually_ge_atTop L,ht.eventually_ge_atTop L,hu R,hu (-R)]
    with n hs' ht' hp hm
  exact hL _ hs' _ ht' (hpos n) (ha n) (hsource n) hp (by simpa only [sub_eq_add_neg] using hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
