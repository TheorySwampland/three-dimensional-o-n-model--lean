module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Environment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! Stop a positive-field path at the first entrance to an intact
region. The continuation is a magnetization in the remaining environment.
Any bound by a sum of ordinary responses can be reassembled exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Filter StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.Bridge
open Ring.Patch (field magnet fixed tendsto_magnet)
open Chain.Signed (environment)

variable {V E α : Type} [Fintype E] [Fintype V] [DecidableEq V] (g : Bridge.Graph V E)
    (S : Finset V) {t : ℝ} {A : V → Prop} {x : V} {c K : ℝ}

theorem magnet_le_fixed (x : V) (ht : 0 ≤ t) : magnet g x S t ≤ fixed g x S := by
  apply ge_of_tendsto (tendsto_magnet g x S)
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [← response_ghost _ _ ht, ← response_ghost _ _ (ht.trans hu), response_one, response_one]
  refine StatisticalMechanics.FixedCenter.Four.Word.fourier_mono _ (ghost g S ht).nonneg
    (B := (ghost g S (ht.trans hu)).coupling) ?_ _
  rintro (e | y)
  · exact le_rfl
  change field S t y ≤ field S u y
  unfold field
  split <;> simp [hu]

theorem fixed_le_one (x : V) : fixed g x S ≤ 1 := by
  rw [← response_eq_fixed, response_one]
  exact XY.Current.fourier_le_one _ _ _

def gate (A : V → Prop) : Option V → Prop
  | none => True
  | some y => A y

theorem ghost_entrance (ht : 0 ≤ t) (hs : ∀ i ∈ S, A i)
    {j : Option V} {r : Option V → ℝ}
    (hr : Entered (ghost g S ht) 1 (gate A) j r) :
    ∃ y : V, j = some y ∧ Entered g 1 A y (r ∘ some) := by
  obtain ⟨i,hi,hij⟩ := hr.adjacent
  cases i with
  | none => exact (hi trivial).elim
  | some i =>
    cases j with
    | none =>
      have h : i ∉ S := fun h => hi (hs i h)
      exact (hij (by rw [ghost_last, field, ite_eq_right h, zero_div])).elim
    | some y =>
      rw [ghost_jump] at hij
      exact ⟨y,rfl,hr.inside,⟨i,hi,hij⟩,fun k => hr.nonnegative (some k),
        fun k => hr.decrease (some k),fun k hk => hr.intact (some k) hk⟩

theorem response_at_entrance (ht : 0 ≤ t) {r : Option V → ℝ}
    (ho : r none = 1) (hx : r (some x) = 1) (hs : ∀ i ∈ S, r (some i) = 1) :
    response (ghost g S ht) r (some x) none = magnet (environment g (r ∘ some)) x S t := by
  have hw : (ghost g S ht).weaken r = (ghost (environment g (r ∘ some)) S ht).coupling := by
    funext e
    cases e with
    | inl e => rfl
    | inr y =>
      by_cases h : y ∈ S
      · simp [Bridge.Graph.weaken, ghost, field, h, ho, hs y h]
      · simp [Bridge.Graph.weaken, ghost, field, h]
  rw [← response_ghost _ _ ht, response_one, response, ho, hx, Real.sqrt_one, one_mul, one_mul, hw]
  rfl

theorem magnet_first (ht : 0 ≤ t) (hs : ∀ i ∈ S, A i) (hx : ¬ A x)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (T : Finset α) (F : α → V)
    (he : ∀ j q, Entered g 1 A j q →
      c * magnet (environment g q) j S t ≤ K * ∑ i ∈ T, response g q j (F i)) :
    c * magnet g x S t ≤ K * ∑ i ∈ T, response g 1 x (F i) := by
  let G := ghost g S ht
  have hu : ∀ i, ¬ gate A i → erase i = 1 := by
    rintro (_ | y) hy
    · exact (hy trivial).elim
    rfl
  have h₁ (i : V) : response G erase (some x) (some i) = response g 1 x i := by
    have h := response_erase g S ht 1 x i
    rw [mul_one, show (1 : Option V → ℝ) ∘ some = 1 from rfl] at h
    exact h
  simp_rw [← h₁, ← response_ghost _ _ ht]
  refine first_sum G erase_nonneg erase_le (a := some x) (A := gate A) hx
    (b := none) trivial hu hc hK T (some ∘ F) fun j r hr => ?_
  obtain ⟨y,rfl,hy⟩ := ghost_entrance g S ht hs hr
  dsimp only [G,Function.comp_apply]
  rw [response_at_entrance g S ht (hr.intact none trivial) (hr.intact (some y) hr.inside)
    (fun i hi => hr.intact (some i) (hs i hi))]
  simp_rw [response_erase]
  exact he _ _ hy

theorem fixed_first (hs : ∀ i ∈ S, A i) (hx : ¬ A x)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (T : Finset α) (F : α → V)
    (he : ∀ j q, Entered g 1 A j q →
      c * fixed (environment g q) j S ≤ K * ∑ i ∈ T, response g q j (F i)) :
    c * fixed g x S ≤ K * ∑ i ∈ T, response g 1 x (F i) := by
  refine le_of_tendsto ((tendsto_magnet g x S).const_mul c) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine magnet_first g S ht hs hx hc hK T F fun j q hq => ?_
  exact (mul_le_mul_of_nonneg_left (magnet_le_fixed _ S j ht) hc).trans (he j q hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
