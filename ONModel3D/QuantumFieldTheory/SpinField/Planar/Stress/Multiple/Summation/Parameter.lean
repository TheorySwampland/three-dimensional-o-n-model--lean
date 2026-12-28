module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Uniform
public import Mathlib.Tactic.Linarith

/-! # Independent variation of the bounded parameters at the endpoints of each scale interval -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Filter
open scoped Topology

variable {ι E U X : Type*} [DecidableEq ι] [NormedAddCommGroup E]
  {f : (ι → ℕ) → U → E} {g : U → E}

/-- A directional limit along a single axis identifies two values of
the joint limit. The threshold in that directional limit may depend on
all the other, fixed coordinates. -/
theorem limit_eq_of_axis_eventually (h : TendstoUniformly f g atTop)
    (i : ι) (u v : U)
    (he : ∀ᶠ n in atTop, Tendsto
      (fun k => f (Function.update n i k) u - f (Function.update n i k) v) atTop (𝓝 0)) :
    g u = g v := by
  let d := g u - g v
  have ht : Tendsto (fun n => f n u - f n v) atTop (𝓝 d) :=
    (h.tendsto_at u).sub (h.tendsto_at v)
  by_contra hne
  have hd : 0 < dist d 0 := dist_pos.mpr (sub_ne_zero.mpr hne)
  have hp : 0 < dist d 0 / 2 := half_pos hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht _ hp)
  obtain ⟨n,hn,hlim⟩ := ((eventually_ge_atTop N).and he).exists
  obtain ⟨k,hk,hl⟩ := ((eventually_ge_atTop (n i)).and
    (Metric.tendsto_nhds.mp hlim _ hp)).exists
  have hm : n ≤ Function.update n i k := by
    intro j
    by_cases hj : j = i
    · simpa only [hj,Function.update_self] using hk
    · rw [Function.update_of_ne hj]
  have hu := hN _ (hn.trans hm)
  rw [dist_comm _ d] at hu
  linarith only [hu,hl,dist_triangle d
    (f (Function.update n i k) u - f (Function.update n i k) v) 0]

theorem limit_eq_of_axis (h : TendstoUniformly f g atTop)
    (i : ι) (u v : U)
    (he : ∀ n, Tendsto
      (fun k => f (Function.update n i k) u - f (Function.update n i k) v) atTop (𝓝 0)) :
    g u = g v :=
  limit_eq_of_axis_eventually h i u v (Eventually.of_forall he)

section Parameter

variable [Fintype ι] {V : ι → Type*} {F : (ι → ℕ) → ((∀ i, V i) × X) → E}
  {G : ((∀ i, V i) × X) → E}

/-- Replace the scale parameters one at a time. The auxiliary test point x
is unchanged throughout. -/
theorem limit_independent (h : TendstoUniformly F G atTop)
    (he : ∀ (i : ι) (u v : ∀ i, V i) (x : X), (∀ j, j ≠ i → u j = v j) →
      ∀ n, Tendsto (fun k => F (Function.update n i k) (u,x) -
        F (Function.update n i k) (v,x)) atTop (𝓝 0))
    (u v : ∀ i, V i) (x : X) : G (u,x) = G (v,x) := by
  let w (s : Finset ι) : ∀ j, V j := fun j => if j ∈ s then v j else u j
  have hw (s : Finset ι) : G (u,x) = G (w s,x) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s _ ih =>
      refine ih.trans (limit_eq_of_axis h i (w s,x) (w (insert i s),x) (he i _ _ x ?_))
      intro j hj
      simp [w,hj]
  simpa [w] using hw Finset.univ

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
