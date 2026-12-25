module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Transfer.Converge

/-! Windows on the lattice read through a map of the sites into a finite graph. The
window on the graph is the sum of the window over the fibres of the map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexConjugate Topology

variable {A I : Type*} {N : ℕ+} [DecidableEq I]

/-- The law `m` on `A` reads the law `μ` on `I` through `p`. -/
def Pull (p : A → I) (m : Measure (A → Spin N)) (μ : Measure (I → Spin N)) : Prop :=
  ∀ F : (A → Spin N) → ℂ, Continuous F → corr m F = corr μ fun η => F (η ∘ p)

/-- The window on the graph. -/
def push (p : A → I) (S : Finset A) (f : A → ℝ) (y : I) : ℝ := ∑ x ∈ S with p x = y, f x

variable {p : A → I} {S : Finset A} {f : A → ℝ} {m : Measure (A → Spin N)}
  {μ : Measure (I → Spin N)} {i j k : Fin N}

theorem push_nonneg (hf : ∀ x, 0 ≤ f x) (y : I) : 0 ≤ push p S f y :=
  Finset.sum_nonneg fun _ _ => hf _

theorem push_sum {E : Type*} [NonUnitalNonAssocSemiring E] (c : ℝ → E) (hc0 : c 0 = 0)
    (hc : ∀ a b, c (a + b) = c a + c b) (g : I → E) :
    ∑ y ∈ S.image p, c (push p S f y) * g y = ∑ x ∈ S, c (f x) * g (p x) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem p hx)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hs : c (push p S f y) = ∑ x ∈ S with p x = y, c (f x) :=
    map_sum (⟨⟨c, hc0⟩, hc⟩ : ℝ →+ E) _ _
  rw [hs, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

theorem wave_push (η : I → Spin N) :
    wave i j (S.image p) (push p S f) η = wave i j S f (η ∘ p) :=
  push_sum (fun a : ℝ => (a : ℂ)) (by simp) (by simp) fun y => coord i j (η y)

theorem part_push (η : I → Spin N) :
    part i (S.image p) (push p S f) η = part i S f (η ∘ p) :=
  push_sum (fun a : ℝ => a) rfl (fun _ _ => rfl) fun y => (η y).val i

theorem source_push (a t : ℝ) (η : I → Spin N) :
    source i k (S.image p) (push p S f) a t η = source i k S f a t (η ∘ p) := by
  simp only [source, part_push]

namespace Pull

variable (h : Pull p m μ)
include h

omit [DecidableEq I] in
theorem real {F : (A → Spin N) → ℝ} (hF : Continuous F) :
    ∫ σ, F σ ∂m = ∫ η, F (η ∘ p) ∂μ := by
  simpa only [corr_real] using h (fun σ => (F σ : ℂ)) (by fun_prop)

omit [DecidableEq I] in
theorem kernel (x y : A) : kernel m i j x y = kernel μ i j (p x) (p y) := h _ (by fun_prop)

theorem level : level m i j S f = level μ i j (S.image p) (push p S f) := by
  simp only [Contact.level, wave_push]
  exact h _ (by fun_prop)

theorem deficit : deficit m i j S f = deficit μ i j (S.image p) (push p S f) := by
  simp only [Contact.deficit, ← h.level, wave_push]
  rw [h _ (by fun_prop)]

theorem reach (x : A) : reach m i j S f x = reach μ i j (S.image p) (push p S f) (p x) := by
  simp only [Contact.reach, wave_push]
  exact h _ (by fun_prop)

theorem loss (x : A) : loss m i j S f x = loss μ i j (S.image p) (push p S f) (p x) := by
  simp only [Contact.loss, ← h.level, ← h.reach, wave_push]
  rw [h _ (by fun_prop)]
  rfl

theorem touch {B : Finset A} (hB : Set.InjOn p B) :
    touch m i j S f B = touch μ i j (S.image p) (push p S f) (B.image p) := by
  rw [Contact.touch, Contact.touch, Finset.sum_image hB]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [wave_push]
  exact congrArg (· / _) (h _ (by fun_prop))

theorem leak {B : Finset A} (hB : Set.InjOn p B) :
    leak m i j S f B = leak μ i j (S.image p) (push p S f) (B.image p) := by
  rw [Contact.leak, Contact.leak, Finset.sum_image hB]
  exact Finset.sum_congr rfl fun x _ => by rw [h.reach, h.loss]

theorem tiltMass (t : ℝ) : tiltMass m i S f t = tiltMass μ i (S.image p) (push p S f) t := by
  simp only [Contact.tiltMass, part_push]
  exact h.real (by fun_prop)

theorem lateral (t : ℝ) (x y : A) :
    lateral m i j S f t x y = lateral μ i j (S.image p) (push p S f) t (p x) (p y) := by
  simp only [Contact.lateral, ← h.tiltMass, part_push]
  rw [h.real (by fun_prop)]
  rfl

theorem core (r : ℕ) (a t : ℝ) (x y : A) : core m i j k S f r a t x y =
    core μ i j k (S.image p) (push p S f) r a t (p x) (p y) := by
  simp only [Contact.core, ← h.tiltMass, source_push]
  rw [h _ (by fun_prop)]
  rfl

/-- The spectral bounds are inherited from the graph. -/
theorem bounds {C : ℝ} (hb : Bounds C μ i j k (S.image p)) : Bounds C m i j k S where
  kernel_nonneg x y := by rw [h.kernel]; exact hb.kernel_nonneg _ _
  reach_nonneg f hf x := by rw [h.reach]; exact hb.reach_nonneg _ (push_nonneg hf) _
  loss_nonneg f hf x := by rw [h.loss]; exact hb.loss_nonneg _ (push_nonneg hf) _
  touch_le f hf B := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hx := hb.touch_le _ (push_nonneg (S := S) (p := p) hf) {p x}
    rw [← Finset.image_singleton, ← h.touch (Finset.coe_singleton x ▸ Set.injOn_singleton p x),
      Contact.touch, Finset.sum_singleton, Finset.image_singleton, Finset.sum_singleton,
      ← h.reach] at hx
    exact hx
  lateral_nonneg f hf t ht x y := by
    rw [h.lateral]; exact hb.lateral_nonneg _ (push_nonneg hf) t ht _ _
  lateral_row f hf t ht x := by
    have hx := hb.lateral_row _ (push_nonneg (S := S) (p := p) hf) t ht (p x)
    rw [← h.reach] at hx
    refine le_of_eq_of_le ?_ hx
    simp only [mul_comm (Contact.lateral ..)]
    rw [push_sum (fun a : ℝ => a) rfl (fun _ _ => rfl)]
    exact Finset.sum_congr rfl fun y _ => by rw [h.lateral]
  lateral_le f hf t ht x y := by
    rw [h.lateral, h.kernel, h.reach, h.reach]
    exact hb.lateral_le _ (push_nonneg hf) t ht _ _
  core_lateral f hf a t ha ht x y := by
    rw [h.core, h.lateral, h.reach, h.reach]
    exact hb.core_lateral _ (push_nonneg hf) a t ha ht _ _

/-- The contact comparison is inherited from the graph. -/
theorem contact {C t : ℝ} (hc : Dominated C μ i j k (S.image p)) (hf : ∀ x, 0 ≤ f x)
    {B : Finset A} (hB : Set.InjOn p B) (ht : 0 < t) {a : Fin 4 → A → A → ℝ}
    (ha : ∀ r x y, 0 < a r x y) :
    t ^ 2 * max 0 (Contact.touch m i j S f B - 50 * t ^ 2 * Contact.leak m i j S f B) ^ 2 ≤
      C * Contact.deficit m i j S f * ∑ x ∈ B, ∑ y ∈ B, spread m i j k S f t a x y := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨z, -⟩
  · simp [Contact.touch, Contact.leak]
  have : Nonempty A := ⟨z⟩
  let q := Function.invFunOn p (B : Set A)
  have hq : ∀ x ∈ B, q (p x) = x := fun x hx => hB.leftInvOn_invFunOn hx
  have hx := hc _ (push_nonneg (S := S) (p := p) hf) (B.image p) t ht
    (fun r x y => a r (q x) (q y)) fun r x y => ha _ _ _
  rw [← h.touch hB, ← h.leak hB, ← h.deficit, Finset.sum_image hB] at hx
  refine hx.trans_eq (congrArg _ (Finset.sum_congr rfl fun x hx' => ?_))
  rw [Finset.sum_image hB]
  refine Finset.sum_congr rfl fun y hy' => ?_
  simp only [spread, hq x hx', hq y hy', h.core]

end Pull

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
