module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Positive

/-! Vanishing on all translates inside the wedge extends to every
spacetime translate. Both null frequencies are nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory Set Margin
open Turn (Event origin)
open Critical.Rotation (EnergyPoint)

variable {σ : Measure EnergyPoint} {g : EnergyPoint → ℂ} {f : Event → ℝ}

def observe (σ : Measure EnergyPoint) (g : EnergyPoint → ℂ) (a : Event) : ℂ :=
  ∫ z, g z * Boost.wave (origin a z) ∂σ

theorem weighted (hg : Integrable g σ) (a : Event) :
    Integrable (fun z => g z * Boost.wave (origin a z)) σ :=
  Boost.wave_integrable hg (continuous_origin_frequency a).measurable

private theorem ray_zero (hg : Integrable g σ) {a : Event} (b : ℝ → Event)
    (r : EnergyPoint → ℝ) (hr : Continuous r) (hn : ∀ᵐ z ∂σ, 0 ≤ r z)
    (he : ∀ t z, origin (b t) z = origin a z + t * r z)
    {D : Set ℝ} (ho : IsOpen D) (hv : Convex ℝ D) (hd : D.Nonempty)
    (hb : ∀ t ∈ D, observe σ g (b t) = 0) : observe σ g a = 0 := by
  have hi := weighted hg a
  have hh := edge_zero (positive_differentiableOn hi hr hn) (positive_continuousOn hi hr hn)
    ho hv hd (z := 0)
  have h₀ : positive σ (fun z => g z * Boost.wave (origin a z)) r 0 = 0 := by
    refine hh ?_ le_rfl
    intro t ht
    rw [positive_real,← hb t ht,observe]
    exact integral_congr_ae (.of_forall fun z => by simp only [he,Boost.wave_add,mul_assoc])
  simpa only [observe,positive,zero_mul,mul_zero,Complex.exp_zero,mul_one] using h₀

theorem propagate (hσ : ∀ᵐ z ∂σ, |z.2 0| ≤ z.1) (hg : Integrable g σ)
    (hc : HasCompactSupport f)
    (h : ∀ a, tsupport (fun p => f (p-a)) ⊆ right → observe σ g a = 0)
    (a : Event) : observe σ g a = 0 := by
  obtain ⟨R,hR⟩ := move_inside hc a
  refine ray_zero hg (fun s => move a s 0) (fun z => z.1 + z.2 0)
    (by fun_prop) ?_ ?_ isOpen_Ioi (convex_Ioi R) nonempty_Ioi ?_
  · exact hσ.mono fun _ hz => neg_le_iff_add_nonneg'.mp (abs_le.mp hz).1
  · intro s z
    rw [move_origin,zero_mul,add_zero]
  intro s hs
  refine ray_zero hg (move a s) (fun z => z.1 - z.2 0)
    (by fun_prop) ?_ ?_ isOpen_Iio (convex_Iio (-R)) nonempty_Iio ?_
  · exact hσ.mono fun _ hz => sub_nonneg.mpr (abs_le.mp hz).2
  · intro t z
    rw [move_origin,move_origin,zero_mul,add_zero]
  exact fun t ht => h _ (hR s hs t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
end
