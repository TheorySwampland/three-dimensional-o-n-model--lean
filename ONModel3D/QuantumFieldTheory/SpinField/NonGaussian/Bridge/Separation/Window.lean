module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Ordered

/-! Finite tests and the separated-shell argument in
xy-threshold/separation.md (12)–(13). The quadratic form below is the
second moment of the weighted sum of centered visit indicators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter

abbrev Test := (Site → ℝ) → ℝ

def FiniteTest (u : Test) : Prop :=
  ∃ (s : Finset Site) (w : Site → ℝ), (∀ x ∈ s, 0 ≤ w x) ∧
    ∀ f, u f = ∑ x ∈ s, w x * f x

def pair (E : Site → Site → ℝ) (u v : Test) : ℝ :=
  u fun x => v (E x)

def Positive (E : Site → Site → ℝ) : Prop :=
  ∀ u, FiniteTest u → 0 ≤ pair E u u

variable {E : Site → Site → ℝ} {u v w : Test}

theorem FiniteTest.zero : FiniteTest 0 := ⟨∅,fun _ => 0,by simp⟩

private theorem extend {s t : Finset Site} (h : s ⊆ t) (w f : Site → ℝ) :
    (∑ x ∈ s, w x * f x) = ∑ x ∈ t, (if x ∈ s then w x else 0) * f x := by
  rw [← Finset.sum_subset h (f := fun x => (if x ∈ s then w x else 0) * f x)
    (fun x _ hx => by simp [hx])]
  exact Finset.sum_congr rfl fun x hx => by simp [hx]

theorem FiniteTest.add (hu : FiniteTest u) (hv : FiniteTest v) : FiniteTest (u+v) := by
  obtain ⟨s,a,ha,hs⟩ := hu
  obtain ⟨t,b,hb,ht⟩ := hv
  refine ⟨s ∪ t,fun x => (if x ∈ s then a x else 0) + (if x ∈ t then b x else 0),?_,?_⟩
  · intro x _
    exact add_nonneg (by split; exact ha _ ‹_›; exact le_rfl)
      (by split; exact hb _ ‹_›; exact le_rfl)
  · intro f
    rw [Pi.add_apply,hs,ht,extend (Finset.subset_union_left (s₂ := t)),
      extend (s := t) (Finset.subset_union_right (s₁ := s))]
    simp only [add_mul,Finset.sum_add_distrib]

theorem FiniteTest.mono (hu : FiniteTest u) {f g : Site → ℝ} (h : ∀ x, f x ≤ g x) :
    u f ≤ u g := by
  obtain ⟨s,a,ha,hs⟩ := hu
  rw [hs,hs g]
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x) (ha x hx)

theorem pair_swap (hE : ∀ x y, E x y = E y x) (hu : FiniteTest u) (hv : FiniteTest v) :
    pair E u v = pair E v u := by
  obtain ⟨s,a,_,hs⟩ := hu
  obtain ⟨t,b,_,ht⟩ := hv
  unfold pair
  simp only [hs,ht,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    by rw [hE x y]; ring

theorem pair_add (E : Site → Site → ℝ) (u v w : Test) :
    pair E (u+v) w = pair E u w + pair E v w := rfl

theorem pair_square (hE : ∀ x y, E x y = E y x) (hu : FiniteTest u) (hv : FiniteTest v) :
    pair E (u+v) (u+v) = pair E u u + 2 * pair E u v + pair E v v := by
  rw [pair_add,pair_swap hE hu (hu.add hv),pair_swap hE hv (hu.add hv),
    pair_add,pair_add,pair_swap hE hv hu]
  ring

/-- For every fixed k select k shells. Each step only intersects finitely
many large sets in the same filter. The diagonal contributes linearly. -/
theorem positive_clash {ι : Type} {p : Filter ι} [p.NeBot] {U : ι → Test} {D ε : ℝ}
    (hn : Positive E) (hs : ∀ x y, E x y = E y x) (he : 0 < ε)
    (hu : ∀ i, FiniteTest (U i)) (hd : ∀ i, pair E (U i) (U i) ≤ D)
    (ho : ∀ᶠ i in p, ∀ᶠ j in p, pair E (U i) (U j) ≤ -ε) : False := by
  have h (k : ℕ) : ∃ u : Test, FiniteTest u ∧
      pair E u u ≤ k * (D+ε) - (k:ℝ)^2 * ε ∧
      ∀ᶠ j in p, pair E u (U j) ≤ -(k:ℝ) * ε := by
    induction k with
    | zero => exact ⟨0,FiniteTest.zero,by simp [pair]⟩
    | succ k ih =>
      obtain ⟨u,hf,hq,hl⟩ := ih
      obtain ⟨i,hi,ht⟩ := (hl.and ho).exists
      refine ⟨u+U i,hf.add (hu i),?_,?_⟩
      · rw [pair_square hs hf (hu i),Nat.cast_succ]
        linarith only [hq,hi,hd i]
      · filter_upwards [hl,ht] with j hj hj'
        rw [pair_add,Nat.cast_succ]
        linarith only [hj,hj']
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 ((D+ε)/ε))
  have hk₀ := (le_max_left _ _).trans_lt hk
  have hk₁ := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk)
  obtain ⟨u,hf,hq,_⟩ := h k
  linarith only [hn u hf,hq,mul_lt_mul_of_pos_left hk₁ hk₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
