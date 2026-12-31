module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Section


/-! Integrate a family of local graph measures against position by
testing on bounded measurable tables. The integral remains normal,
even for a moving point measure with nonseparable norm range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Filter Network
open scoped Topology

variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {f g : Ω → N Γ} {w : Ω → ℝ}

structure Dominated (μ : Measure Ω) (f : Ω → N Γ) (w : Ω → ℝ) : Prop where
  test : ∀ u : Table.Map Γ, AEStronglyMeasurable (fun x => N.eval Γ (f x) u) μ
  bound : ∀ᵐ x ∂μ, ‖f x‖ ≤ w x
  finite : Integrable w μ

variable (h : Dominated μ f w)

include h in
theorem Dominated.integrable (u : Table.Map Γ) :
    Integrable (fun x => N.eval Γ (f x) u) μ := by
  refine (h.finite.mul_const ‖u‖).mono' (h.test u) ?_
  filter_upwards [h.bound] with x hx
  exact (N.norm_pair (f x) u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

include h in
theorem Dominated.norm_pair (u : Table.Map Γ) :
    ‖∫ x, N.eval Γ (f x) u ∂μ‖ ≤ (∫ x, w x ∂μ)*‖u‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (h.finite.mul_const ‖u‖) ?_
  filter_upwards [h.bound] with x hx
  exact (N.norm_pair (f x) u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def Dominated.form (h : Dominated μ f w) : Table.Map Γ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ x, N.eval Γ (f x) u ∂μ
      map_add' := fun a b => by
        simp only [map_add]
        exact integral_add (h.integrable a) (h.integrable b)
      map_smul' := fun c a => by
        simp only [map_smul,smul_eq_mul,RingHom.id_apply]
        exact integral_const_mul _ _ }
    _ h.norm_pair

theorem Dominated.normal (h : Dominated μ f w) : h.form ∈ Magnetic.normal Γ := by
  intro u C hC hu ht
  have hs : Tendsto (fun n => ∫ x, N.eval Γ (f x) (u n) ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => w x*C)
      (fun n => h.test (u n)) (h.finite.mul_const C) (fun n => ?_)
      (.of_forall fun x => (f x).property u C hC hu ht)
    filter_upwards [h.bound] with x hx
    exact (N.norm_pair (f x) (u n)).trans (mul_le_mul hx (hu n) (norm_nonneg _) ((norm_nonneg _).trans hx))
  rw [integral_zero] at hs
  exact hs

def Dominated.integral (h : Dominated μ f w) : N Γ := ⟨h.form,h.normal⟩

theorem Dominated.eval (h : Dominated μ f w) (u : Table.Map Γ) :
    N.eval Γ h.integral u = ∫ x, N.eval Γ (f x) u ∂μ := rfl

theorem Dominated.norm (h : Dominated μ f w) : ‖h.integral‖ ≤ ∫ x, w x ∂μ :=
  ContinuousLinearMap.opNorm_le_bound h.form
    (integral_nonneg_of_ae (h.bound.mono fun _ hx => (norm_nonneg _).trans hx)) h.norm_pair

theorem Dominated.difference {v p : Ω → ℝ} (h : Dominated μ f w) (k : Dominated μ g v)
    (hp : Integrable p μ) (he : ∀ᵐ x ∂μ, ‖f x-g x‖ ≤ p x) :
    ‖h.integral-k.integral‖ ≤ ∫ x, p x ∂μ := by
  refine ContinuousLinearMap.opNorm_le_bound (h.form-k.form)
    (integral_nonneg_of_ae (he.mono fun _ hx => (norm_nonneg _).trans hx)) (fun u => ?_)
  change ‖(∫ x, N.eval Γ (f x) u ∂μ)-(∫ x, N.eval Γ (g x) u ∂μ)‖ ≤ _
  rw [← integral_sub (h.integrable u) (k.integrable u),← integral_mul_const]
  refine norm_integral_le_of_norm_le (hp.mul_const _) ?_
  filter_upwards [he] with x hx
  exact (N.norm_pair (f x-g x) u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
