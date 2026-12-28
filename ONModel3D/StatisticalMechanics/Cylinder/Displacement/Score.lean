module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Endpoint

/-! Normalized divergence of the marked angular flow on the original spin space. -/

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

def rise (J : V → V → ℝ) (f : V → ℝ) (P : V → ℝ) (i : V) :=
  f i + ∑ j, J i j * P j

def drift (J : V → V → ℝ) (f e P Q : V → ℝ) (i : V) :=
  rise J f P i * Q i - P i * rise J e Q i

def score (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N) (f : V → ℝ)
    (i : V) (σ : V → Spin N) :=
  drift J f (along E.q H) (fun j => endpoint J H E.p f j σ)
    (fun j => endpoint J H E.q (along E.q H) j σ) i

theorem continuous_score (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (f : V → ℝ) (i : V) : Continuous (score J H E f i) := by
  unfold score drift rise
  have ht := continuous_endpoint J H
  fun_prop

theorem blind_score (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (f : V → ℝ) (i : V) :
    blind E.p (score J H E f i) ∧ blind E.q (score J H E f i) := by
  constructor
  · intro s σ
    simp only [score,endpoint_blind J H E.norm_p f _ s σ,
      endpoint_other J H E.norm_p E.inner_qp _ _ s σ]
  · intro s σ
    simp only [score,endpoint_blind J H E.norm_q _ _ s σ,
      endpoint_other J H E.norm_q E.orthogonal _ _ s σ]

omit [DecidableEq V] in
theorem sum_drift (hs : ∀ i j, J i j = J j i) (f e P Q : V → ℝ) :
    ∑ i, drift J f e P Q i = ∑ i, (f i * Q i - P i * e i) := by
  have he : (∑ i, ∑ j, J i j * P j * Q i) = ∑ i, ∑ j, P i * (J i j * Q j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j]; ring
  simp only [drift,rise,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,he]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
