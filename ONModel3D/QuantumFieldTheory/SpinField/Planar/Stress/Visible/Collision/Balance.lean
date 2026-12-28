module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Moment

/-!
# From integrated divergences to annular compatibility

The same moment functional computes an angular response for either
choice of the active tensor. All uses of integrability take place at
a single positive width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Multiple.Expansion.Window.Table (ringRegion)
open scoped Topology ContDiff

variable {P : Diagram} {g : RealTest}

private theorem reverse_sum (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ j, ∑ i, f a j i = ∑ i, ∑ j, ∑ a, f a j i := by
  calc
    _ = ∑ a, ∑ i, ∑ j, f a j i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, f a j i := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def torque (P : Diagram) (g : RealTest) (R : Tensor) (k l : Fin 3) : ℝ :=
  ∫ x, ∑ i, ∑ j, P i j k l x * R.mulVec x j * wardPartial ℝ i g x

theorem rotation_moment (h : Testable P)
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion)
    (R : Tensor) (k l : Fin 3) :
    rotation (moment P g) R k l = torque P g R k l := by
  let F (a j i : Fin 3) (x : Point 2) :=
    R j a * (P i j k l x * (x a * wardPartial ℝ i g x))
  have hf (a j i) : Integrable (F a j i) := (h.linear hcut a i j k l).const_mul _
  have hs (a j) : Integrable (fun x => ∑ i, F a j i x) :=
    integrable_finsetSum _ (fun i _ => hf a j i)
  have ht (a) : Integrable (fun x => ∑ j, ∑ i, F a j i x) :=
    integrable_finsetSum _ (fun j _ => hs a j)
  trans ∫ x, ∑ a, ∑ j, ∑ i, F a j i x
  · rw [integral_finsetSum _ (fun a _ => ht a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ (fun j _ => hs a j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, ← Finset.mul_sum, moment, entry, integral_const_mul]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [reverse_sum (fun a j i => F a j i x)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by dsimp only [F]; ring

variable {α : Type*} {p : Filter α} {Q : α → Diagram}

def Weak (p : Filter α) (Q : α → Diagram) : Prop :=
  ∀ f : RealTest, tsupport ⇑f ⊆ ringRegion → ∀ j k l : Fin 3,
    Small p (fun t => ∫ x, ∑ i, Q t i j k l x * wardPartial ℝ i f x)

theorem Weak.quadratic_sum (h : Weak p Q)
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion)
    (a b j l : Fin 3) : Small p (fun t => testSum (Q t) g a b j l) := by
  have ht (k : Fin 3) := h _ (quadratic_support hcut a b k) j k l
  unfold Small at ht
  simpa only [Small, testSum, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun k _ => ht k)

theorem rotation_limit (h : ∀ᶠ t in p, Testable (Q t))
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion)
    {R : Tensor} {k l : Fin 3} {d : ℝ}
    (hr : Tendsto (fun t => torque (Q t) g R k l) p (𝓝 d)) :
    Tendsto (fun t => rotation (moment (Q t) g) R k l) p (𝓝 d) := by
  refine hr.congr' ?_
  filter_upwards [h] with t ht
  exact (rotation_moment ht hcut R k l).symm

theorem symmetric_moment {P : Diagram}
    (hs : ∀ i j k l, P i j k l = P i j l k) (g : RealTest) :
    SymmetricTail (moment P g) := by
  intro a j k l
  exact integral_congr_ae (Eventually.of_forall fun x =>
    Finset.sum_congr rfl fun i _ => by rw [hs i j k l])

theorem annular_of_weak (h : ∀ᶠ t in p, Testable (Q t))
    (hs : ∀ t i j k l, Q t i j k l = Q t j i k l)
    (ht : ∀ t i j k l, Q t i j k l = Q t i j l k)
    (h₁ : Weak p Q) (h₂ : Weak p (fun t => exchange (Q t)))
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion)
    (hp : ∀ R : Tensor, R.transpose = -R → ∀ k l,
      Small p (fun t => torque (exchange (Q t)) g R k l)) :
    Annular p (fun t => moment (Q t) g) (fun t => moment (exchange (Q t)) g) := by
  refine ⟨fun t => symmetric_moment (ht t) g,
    fun t => symmetric_moment (fun i j k l => hs t k l i j) g, ?_, ?_⟩
  · intro a j b l
    have hm := (h₂.quadratic_sum hcut a b l j).sub (h₁.quadratic_sum hcut a b j l)
    unfold Small at hm ⊢
    refine hm.congr' ?_
    filter_upwards [h] with t ht'
    exact moment_eq ht' hcut a b j l
  · intro R hR k l
    exact rotation_limit (Q := fun t => exchange (Q t)) (h.mono fun _ he => he.exchange)
      hcut (hp R hR k l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision
end
