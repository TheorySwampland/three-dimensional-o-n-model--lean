module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Remote
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Bias

/-! Marked endpoints written directly on the full spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

open LayerBridge.Capacity (mean_add mean_sub mean_const_mul mean_mono mean_const
  mean_le abs_mean_le)

def endpoint (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (f : V → ℝ) (i : V) (σ : V → Spin N) :=
  ∑ j, axisKernel J H v i j σ * f j

theorem endpoint_eq (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (f : V → ℝ) (i : V) (σ : V → Spin N) :
    endpoint J H v f i σ = along v (vectors σ) i *
      reading J (along v H) f (along v (vectors σ)) i := sum_kernel _ _ _

theorem continuous_endpoint (J : V → V → ℝ) (H : V → SpinSpace N)
    (v : SpinSpace N) (f : V → ℝ) (i : V) :
    Continuous (endpoint J H v f i) :=
  continuous_finsetSum _ fun j _ => (continuous_axisKernel i j).mul continuous_const

theorem endpoint_own (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N) (hv : ‖v‖ = 1)
    (i : V) : endpoint J H v (along v H) i =
      conditional J H v (fun σ => along v (vectors σ) i) := by
  funext σ
  rw [endpoint_eq,reading_own hs,conditional]
  simp only [along_mirror hv,signed_mem,mul_comm _ (along v (vectors σ) i)]
  rw [sign_linear]

theorem endpoint_blind (J : V → V → ℝ) (H : V → SpinSpace N) (hv : ‖v‖ = 1)
    (f : V → ℝ) (i : V) : blind v (endpoint J H v f i) := by
  intro s σ
  simp only [endpoint,axisKernel,along_mirror hv,kernel_signed]

theorem endpoint_other (J : V → V → ℝ) (H : V → SpinSpace N) (hu : ‖u‖ = 1)
    (hvu : ⟪v,u⟫_ℝ = 0) (f : V → ℝ) (i : V) : blind u (endpoint J H v f i) := by
  intro s σ
  simp only [endpoint,axisKernel,along_other hu hvu]

theorem endpoint_nonneg (hJ : ∀ i j, 0 ≤ J i j) (H : V → SpinSpace N) (v : SpinSpace N)
    (hf : ∀ i, 0 ≤ f i) (i : V) (σ : V → Spin N) :
    0 ≤ endpoint J H v f i σ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (kernel_nonneg hJ _ _ _) (hf j)

omit [Fintype V] [DecidableEq V] in
theorem axis_le (hv : ‖v‖ = 1) (i : V) (σ : V → Spin N) :
    |along v (vectors σ) i| ≤ 1 := by
  simpa only [along,vectors,Real.norm_eq_abs,hv,norm_eq_of_mem_sphere,mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) v (σ i).val

theorem endpoint_le_one (h : Control J H D) (hv : ‖v‖ = 1)
    (hf : ∀ i, f i ≤ along v H i) (i : V) (σ : V → Spin N) :
    endpoint J H v f i σ ≤ 1 := by
  refine le_trans (b := endpoint J H v (along v H) i σ) ?_ ?_
  · exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hf j) (kernel_nonneg h.nonneg _ _ _)
  · rw [endpoint_own h.symm H hv]
    exact (le_abs_self _).trans (conditional_abs _ _ _ (axis_le hv i) _)

theorem mean_endpoint (hN : 2 ≤ N.val) (hs : ∀ i j, J i j = J j i) (hv : ‖v‖ = 1)
    (hu : ‖u‖ = 1) (hH : ∀ i, ⟪H i, u⟫_ℝ = 0) (f : V → ℝ) (i : V) :
    mean (spinAction J H) (endpoint J H v f i) =
      ∑ j, f j * mean (spinAction J H)
        (fun σ => along u (vectors σ) i * along u (vectors σ) j) := by
  unfold endpoint
  simp only [mul_comm _ (f _)]
  rw [FixedCenter.Large.Window.mean_sum continuous_spinAction _
    (fun j σ => f j * axisKernel J H v i j σ)
    (fun j => continuous_const.fun_mul (continuous_axisKernel i j))]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mean_const_mul, mean_axisKernel hN hs hv hu hH]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
