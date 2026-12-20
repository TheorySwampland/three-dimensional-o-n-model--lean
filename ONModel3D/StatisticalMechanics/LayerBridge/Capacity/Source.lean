module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Current

/-! Global and local variations of the two sources in ising-ii/center.md,
lines 29–35, and os/vector/shell.md, lines 29–44. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open LeeYang

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {a j : Fin N}
    {U : (I → Spin N) → ℝ} {r f g : I → ℝ} (u v : E → I) (J : E → ℝ)

private theorem changes_field (haj : a ≠ j) (r f g : I → ℝ) (t s : ℝ) (hU : Fixed a j U) :
    Changes a j r (field u v J j f g t s U) (fun σ =>
      -current u v J a j r σ + t * projection (fun i => r i * f i) a σ +
        s * projection (fun i => r i * g i) a σ) := by
  intro τ σ
  have hu : HasDerivAt (fun z => U (turn a j r z σ)) 0 τ :=
    (hasDerivAt_const τ (U σ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => hU r z σ)
  have he := (changes_exchange u v J a j r τ σ).fun_add hu
  have hf := (changes_projection haj r f τ σ).const_mul t
  have hg := (changes_projection haj r g τ σ).const_mul s
  simpa only [field, add_zero] using (he.fun_add hf).fun_add hg

theorem changes_global (haj : a ≠ j) (f g : I → ℝ) (t s : ℝ) (hU : Fixed a j U) :
    Changes a j (fun _ => 1) (field u v J j f g t s U)
      (fun σ => t * projection f a σ + s * projection g a σ) := by
  simpa [current] using changes_field u v J haj (fun _ => 1) f g t s hU

theorem changes_local (haj : a ≠ j) (t s : ℝ) (hU : Fixed a j U)
    (hf : ∀ i, r i * f i = f i) (hg : ∀ i, r i * g i = 0) :
    Changes a j r (field u v J j f g t s U)
      (fun σ => t * projection f a σ - current u v J a j r σ) := by
  have hz (σ : I → Spin N) : projection (fun _ => 0) a σ = 0 := by simp [projection]
  simpa only [funext hf, funext hg, hz, mul_zero, add_zero, neg_add_eq_sub] using
    changes_field u v J haj r f g t s hU

theorem changes_local_transverse (haj : a ≠ j) (hf : ∀ i, r i * f i = f i) :
    Changes a j r (projection f a) (fun σ => -projection f j σ) := by
  simpa only [funext hf] using changes_transverse haj r f

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
