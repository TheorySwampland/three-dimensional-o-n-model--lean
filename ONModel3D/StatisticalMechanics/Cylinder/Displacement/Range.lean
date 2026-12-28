module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Source

/-! Pointwise control of the divergence by marked endpoints at the site and its neighbors. -/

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

structure Label (H : V → SpinSpace N) (E : Axes N) (f : V → ℝ) : Prop where
  same : along E.p H = along E.q H
  nonneg : ∀ i, 0 ≤ f i
  le : ∀ i, f i ≤ along E.p H i

omit [Fintype V] [DecidableEq V] in
theorem Label.right (h : Label H E f) : ∀ i, 0 ≤ along E.q H i := by
  rw [← h.same]
  exact fun i => (h.nonneg i).trans (h.le i)

omit [DecidableEq V] in
theorem rise_bound (h : Control J H D) (hv : ‖v‖ = 1)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, f i ≤ along v H i)
    {P : V → ℝ} (hP : ∀ i, P i ∈ Set.Icc (0:ℝ) 1) (i : V) :
    rise J f P i ∈ Set.Icc (0:ℝ) D := by
  have hi : f i ≤ ‖H i‖ := (hg i).trans ((le_abs_self _).trans (by
    simpa only [along,Real.norm_eq_abs,hv,one_mul] using norm_inner_le_norm (𝕜 := ℝ) v (H i)))
  refine ⟨add_nonneg (hf i) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (h.nonneg i j) (hP j).1), ?_⟩
  rw [rise,add_comm]
  exact (add_le_add (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (h.nonneg i j) (hP j).2) hi).trans (h.row i)

def expense (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N) (f : V → ℝ)
    (D : ℝ) (i : V) (σ : V → Spin N) :=
  rise J f (fun j => endpoint J H E.p f j σ) i + D * endpoint J H E.p f i σ

theorem continuous_expense (J : V → V → ℝ) (H : V → SpinSpace N)
    (E : Axes N) (f : V → ℝ) (D : ℝ) (i : V) : Continuous (expense J H E f D i) := by
  have ht := continuous_endpoint J H
  unfold expense rise
  fun_prop

theorem score_le (h : Control J H D) (hf : Label H E f) (i : V) (σ : V → Spin N) :
    |score J H E f i σ| ≤ expense J H E f D i σ ∧ expense J H E f D i σ ≤ 2*D := by
  let P j := endpoint J H E.p f j σ
  let Q j := endpoint J H E.q (along E.q H) j σ
  have hP (j : V) : P j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨endpoint_nonneg h.nonneg _ _ hf.nonneg j σ, endpoint_le_one h E.norm_p hf.le j σ⟩
  have hQ (j : V) : Q j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨endpoint_nonneg h.nonneg _ _ hf.right j σ,endpoint_le_one h E.norm_q (fun _ => le_rfl) j σ⟩
  have hx := rise_bound h E.norm_p hf.nonneg hf.le hP i
  have hy := rise_bound h E.norm_q hf.right (fun _ => le_rfl) hQ i
  constructor
  · change |rise J f P i * Q i - P i * rise J (along E.q H) Q i| ≤ rise J f P i + D * P i
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hx.1 (hQ i).1),
      abs_of_nonneg (mul_nonneg (hP i).1 hy.1),mul_comm (P i)]
    exact add_le_add (mul_le_of_le_one_right hx.1 (hQ i).2)
      (mul_le_mul_of_nonneg_right hy.2 (hP i).1)
  · rw [two_mul]
    exact add_le_add hx.2 (mul_le_of_le_one_right h.positive.le (hP i).2)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
