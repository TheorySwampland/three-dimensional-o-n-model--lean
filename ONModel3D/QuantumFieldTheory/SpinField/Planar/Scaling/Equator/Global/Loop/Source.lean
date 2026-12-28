module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Cap

/-! Combine the short-tube estimate with the spherical cap expansion.
The absolute estimate is taken over all meshes. The signed identity
is required only along dyadic refinements at each fixed source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop

open Filter Set
open scoped Topology

open MeasureTheory Real

variable {η : ℝ × ℝ → ℝ} {J : ℝ → ℝ × ℝ → ℝ} {d : ℝ → ℕ → ℕ → ℝ × ℝ → ℝ}
  {A C : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {m f : ℝ}

/-- The joint test weight is included in each of the readings J and d.
In the fine mesh error the coefficient C may grow at an arbitrary rate
with the source strength. -/
structure Tube (J : ℝ → ℝ × ℝ → ℝ) (d : ℝ → ℕ → ℕ → ℝ × ℝ → ℝ)
    (A C : ℝ → ℝ) : Prop where
  integrable : ∀ᶠ T in atTop, Integrable (J T)
  coarse : Tendsto (fun T => ∫ z, |J T z|) atTop (𝓝 0)
  small : Tendsto A atTop (𝓝 0)
  end_bound : ∀ᶠ T in atTop, ∀ᶠ n in atTop, ∀ l ∈ Finset.Ioc (4 * n) (12 * n),
    Integrable (d T n l) ∧ (∫ z, |d T n l z|) ≤
      arc n * (A T + C T * (arc n ^ (1 / 8 : ℝ) * log (exp 1 / arc n)))

/-- The signed latitude limit uses the same weighted readings as the
two absolute estimates. -/
def LatitudeLimit (η : ℝ × ℝ → ℝ) (J : ℝ → ℝ × ℝ → ℝ)
    (d : ℝ → ℕ → ℕ → ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ T in atTop, Tendsto (fun j : ℕ => ∫ z, circle J d T (2 ^ j) z)
    atTop (𝓝 (∫ z, latitude η (u T) z))

theorem Tube.source (h : Tube J d A C) (hw : Weight η) (hl : LatitudeLimit η J d u)
    (he : Expansion η u (m + f)) :
    ∃ r E : ℝ → ℝ, Loop volume (circle J d) r E m f := by
  let r := fun T => (∫ z, latitude η (u T) z) - 2 * (m + f)
  let E := fun T => (∫ z, |J T z|) + 2 * (π * A T)
  refine ⟨r, E, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.integrable, h.end_bound] with T hi hd
    exact circle_limsup hi (short_end_tendsto (C T)) hd
  · simpa only [mul_zero, add_zero] using h.coarse.add ((h.small.const_mul π).const_mul 2)
  · filter_upwards [hl] with T ht
    simpa only [r, add_sub_cancel] using ht
  · simpa only [sub_self] using (hw.limit he).sub_const (2 * (m + f))

/-- The coefficient in front of the growing sine has disappeared
before the strong-source limit is taken. -/
theorem Tube.value (h : Tube J d A C) (hw : Weight η) (hl : LatitudeLimit η J d u)
    (he : Expansion η u (m + f)) : m = -f := by
  obtain ⟨_, _, hloop⟩ := h.source hw hl he
  exact hloop.value

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop
end
