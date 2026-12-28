module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Score

/-! Projecting a transverse source onto the magnitudes of its two colors. -/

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

def component (v : SpinSpace N) (i : V) (σ : V → Spin N) := along v (vectors σ) i

def source (E : Axes N) (f : V → ℝ) (σ : V → Spin N) :=
  ∑ i, f i * (component E.q i σ - component E.p i σ)

omit [Fintype V] [DecidableEq V] in
theorem continuous_component (v : SpinSpace N) (i : V) : Continuous (component v i) :=
  (continuous_apply i).comp ((continuous_along v).comp continuous_vectors)

omit [DecidableEq V] in
theorem continuous_source (E : Axes N) (f : V → ℝ) : Continuous (source E f) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_component E.q i).sub (continuous_component E.p i))

theorem conditional_blind (J : V → V → ℝ) (H : V → SpinSpace N)
    (hv : blind v F) : conditional J H v F = F := by
  unfold blind at hv
  funext σ
  simp only [conditional,hv,sign_const]

theorem posterior_p (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N) (E : Axes N) (i : V) :
    posterior J H E (component E.p i) = endpoint J H E.p (along E.p H) i := by
  have he : blind E.q (component E.p i) := fun s σ =>
    congrFun (along_other E.norm_q E.orthogonal s σ) i
  rw [posterior,conditional_blind _ _ he,endpoint_own hs _ E.norm_p]
  rfl

theorem posterior_q (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N) (E : Axes N) (i : V) :
    posterior J H E (component E.q i) = endpoint J H E.q (along E.q H) i := by
  have he := endpoint_other J H E.norm_p E.inner_qp (along E.q H) i
  rw [posterior]
  show conditional J H E.p (conditional J H E.q (fun σ => along E.q (vectors σ) i)) = _
  rw [← endpoint_own hs _ E.norm_q,conditional_blind _ _ he]

theorem posterior_source (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N)
    (E : Axes N) (f : V → ℝ) (σ : V → Spin N) :
    posterior J H E (source E f) σ =
      ∑ i, f i * (endpoint J H E.q (along E.q H) i σ - endpoint J H E.p (along E.p H) i σ) := by
  simp_rw [← posterior_q hs H E, ← posterior_p hs H E]
  simp only [posterior, conditional,source,sign_sum,sign_linear,sign_sub]

theorem sum_endpoint (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N)
    (v : SpinSpace N) (f g : V → ℝ) (σ : V → Spin N) :
    ∑ i, endpoint J H v f i σ * g i = ∑ i, f i * endpoint J H v g i σ := by
  simp only [endpoint,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold axisKernel
  rw [kernel_symm hs _ j i]
  ring

theorem sum_score (hs : ∀ i j, J i j = J j i) (hH : along E.p H = along E.q H)
    (f : V → ℝ) (σ : V → Spin N) :
    ∑ i, score J H E f i σ = posterior J H E (source E f) σ := by
  unfold score
  rw [sum_drift hs, Finset.sum_sub_distrib, sum_endpoint hs,
    posterior_source hs H E]
  simp only [hH,mul_sub,Finset.sum_sub_distrib]

theorem mean_score (hs : ∀ i j, J i j = J j i) (hH : along E.p H = along E.q H)
    (f : V → ℝ) (hF : Continuous F) :
    mean (spinAction J H) (fun σ => F σ * posterior J H E (source E f) σ) =
      ∑ i, mean (spinAction J H) (fun σ => score J H E f i σ * F σ) := by
  simp only [← sum_score hs hH, Finset.sum_mul, mul_comm (F _)]
  exact FixedCenter.Large.Window.mean_sum continuous_spinAction _
    (fun i σ => score J H E f i σ * F σ)
    (fun i => (continuous_score _ _ _ _ i).fun_mul hF)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
