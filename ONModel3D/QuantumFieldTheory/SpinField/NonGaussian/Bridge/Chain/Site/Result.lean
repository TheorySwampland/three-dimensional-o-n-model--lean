module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Comb

/-! One site on every graph at which all masses of legs, arms and tails converge, and at which the limits satisfy the composite leg inequality for all finite nonnegative combinations of windows and marks together with the positivity of the centred square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {U : Ultrafilter ι} {A : ι → Place P} {C : P → ℝ} {D : ℝ}
  {x : ∀ i, (A i).I} {N : Numbers P}

namespace Numbers

/-- All numbers are nonnegative, and the two pairings are symmetric. -/
structure Symmetric (N : Numbers P) : Prop where
  leg : ∀ p, 0 ≤ N.leg p
  arm : ∀ p k, 0 ≤ N.arm p k
  pair : ∀ p q, 0 ≤ N.pair p q
  cross : ∀ p k q, 0 ≤ N.cross p k q
  arms : ∀ p q k l, 0 ≤ N.arms p q k l
  tail : ∀ p q k l, 0 ≤ N.tail p q k l
  pair_comm : ∀ p q, N.pair p q = N.pair q p
  arms_comm : ∀ p q k l, N.arms p q k l = N.arms q p l k

/-- The composite leg inequality for the leg window Σ t p a p, the end window Σ t' p a p and the
mark window Σ s k ψ k. -/
def Composite (N : Numbers P) : Prop :=
  ∀ (T T' : Finset P) (K : Finset ℕ) (t t' : P → ℝ) (s : ℕ → ℝ), 0 ≤ t → 0 ≤ t' → 0 ≤ s →
    let a := ∑ p ∈ T, t p * N.leg p
    let m := ∑ k ∈ K, ∑ p ∈ T', s k * t' p * N.arm p k
    let J := ∑ p ∈ T, ∑ q ∈ T, t p * t q * N.pair p q
    let X := ∑ p ∈ T, ∑ k ∈ K, ∑ q ∈ T', t p * s k * t' q * N.cross p k q
    let S := ∑ k ∈ K, ∑ p ∈ T', ∑ l ∈ K, ∑ q ∈ T', s k * t' p * (s l * t' q) * N.arms p q k l
    a^2*S - 2*a*m*X + J*m^2 ≤ 0

/-- The positivity of the square of a time centred at c, for every real c. -/
def Centred (N : Numbers P) : Prop :=
  ∀ (p : P) (K : Finset ℕ) (s : ℕ → ℝ) (c : ℝ), 0 ≤ s →
    0 ≤ c^2 * N.pair p p - 4*c * ∑ k ∈ K, s k * N.cross p k p +
      2 * ∑ k ∈ K, ∑ l ∈ K, s k * s l * (N.arms p p k l + N.tail p p k l + N.tail p p l k)

/-- For one window and one mark the pairing of two arms is at most twice the arm times the mixed
pairing, in units of the leg. -/
theorem Composite.arms_le (h : N.Composite) (hN : N.Symmetric) (p : P) (k : ℕ) (hp : 0 < N.leg p) :
    N.leg p * N.arms p p k k ≤ 2 * N.arm p k * N.cross p k p := by
  have hh := h {p} {p} {k} 1 1 1 zero_le_one zero_le_one zero_le_one
  simp only [Finset.sum_singleton,Pi.one_apply,one_mul] at hh
  have hJ := mul_nonneg (hN.pair p p) (sq_nonneg (N.arm p k))
  refine le_of_mul_le_mul_left ?_ hp
  linarith only [hh,hJ]

end Numbers

theorem Attains.symmetric (h : Attains A U x N) : N.Symmetric where
  leg p := ge_of_tendsto (h.leg p) (.of_forall fun i => mul_nonneg ((A i).single_nonneg _)
    (weigh_nonneg ((A i).leg_nonneg p) fun _ => walk_nonneg _ _))
  arm p k := ge_of_tendsto (h.arm p k) (.of_forall fun i => mul_nonneg ((A i).single_nonneg _)
    (weigh_nonneg ((A i).mark_nonneg k) fun _ => weigh_nonneg ((A i).leg_nonneg p) fun _ =>
      walk_nonneg _ _))
  pair p q := ge_of_tendsto (h.pair p q) (.of_forall fun i => mul_nonneg ((A i).double_nonneg _)
    (weigh_nonneg ((A i).leg_nonneg p) fun _ => weigh_nonneg ((A i).leg_nonneg q) fun _ =>
      walk_nonneg _ _))
  cross p k q := ge_of_tendsto (h.cross p k q) (.of_forall fun i =>
    mul_nonneg ((A i).double_nonneg _) (weigh_nonneg ((A i).leg_nonneg p) fun _ =>
      weigh_nonneg ((A i).mark_nonneg k) fun _ => weigh_nonneg ((A i).leg_nonneg q) fun _ =>
        walk_nonneg _ _))
  arms p q k l := ge_of_tendsto (h.arms p q k l) (.of_forall fun i =>
    mul_nonneg ((A i).double_nonneg _) (weigh_nonneg ((A i).mark_nonneg k) fun _ =>
      weigh_nonneg ((A i).leg_nonneg p) fun _ => weigh_nonneg ((A i).mark_nonneg l) fun _ =>
        weigh_nonneg ((A i).leg_nonneg q) fun _ => walk_nonneg _ _))
  tail p q k l := ge_of_tendsto (h.tail p q k l) (.of_forall fun i =>
    mul_nonneg ((A i).double_nonneg _) (weigh_nonneg ((A i).leg_nonneg p) fun _ =>
      weigh_nonneg ((A i).mark_nonneg k) fun _ => weigh_nonneg ((A i).mark_nonneg l) fun _ =>
        weigh_nonneg ((A i).leg_nonneg q) fun _ => walk_nonneg _ _))
  pair_comm p q := tendsto_nhds_unique (h.pair p q)
    ((h.pair q p).congr fun _ => Place.legLeg_comm)
  arms_comm p q k l := tendsto_nhds_unique (h.arms p q k l)
    ((h.arms q p l k).congr fun _ => Place.armArm_comm)

theorem Attains.centred (h : Attains A U x N) : N.Centred := by
  intro p K s c hs
  have h₁ := tendsto_finsetSum K fun k _ => (h.cross p k p).const_mul (s k)
  have h₂ := tendsto_finsetSum K fun k _ => tendsto_finsetSum K fun l _ =>
    (h.arms p p k l).const_mul (s k * s l)
  have h₃ := tendsto_finsetSum K fun k _ => tendsto_finsetSum K fun l _ =>
    (h.tail p p k l).const_mul (s k * s l)
  have hh := ge_of_tendsto (((((h.pair p p).const_mul (c^2)).sub (h₁.const_mul (4*c))).add
    (h₂.const_mul 2)).add (h₃.const_mul 4)) (.of_forall fun i => by
      have := (A i).second_positive (x i) ((A i).leg_nonneg p)
        (comb_nonneg (T := K) hs (A i).mark_nonneg) c
      rwa [Place.legArm_marks,Place.armArm_marks,Place.legTail_marks] at this)
  refine hh.trans_eq ?_
  have hc : ∑ k ∈ K, ∑ l ∈ K, s k * s l * N.tail p p l k =
      ∑ k ∈ K, ∑ l ∈ K, s k * s l * N.tail p p k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [mul_comm (s l)]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [hc]
  ring

/-- The composite leg inequality in the limit at a quiet site. -/
theorem Regular.composite (hA : Regular A C D U) (hx : Quiet A U x) (h : Attains A U x N) :
    N.Composite := by
  intro T T' K t t' s ht ht' hs a m J X S
  obtain ⟨n,c,hw⟩ := hA.within T T' K ht ht' hs
  let κ : Shape → ℝ
    | .leg => a
    | .arm => m
    | .legs => J
    | .cross => X
    | .arms => S
    | .far => 0
  refine hw.composite hA hx (κ := κ) fun u hf => ?_
  have hu (i : ι) := (A i).worth_shape (x i) (comb_nonneg (T := T) ht (A i).leg_nonneg)
    (comb_nonneg (T := K) hs (A i).mark_nonneg) (comb_nonneg (T := T') ht' (A i).leg_nonneg) u
  simp only [hu]
  cases u
  · simp only [Place.shapeMass,Place.legMass_comb]
    exact tendsto_finsetSum _ fun p _ => (h.leg p).const_mul _
  · simp only [Place.shapeMass,Place.armMass_comb]
    exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun p _ => (h.arm p k).const_mul _
  · simp only [Place.shapeMass,Place.legLeg_comb]
    exact tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => (h.pair p q).const_mul _
  · simp only [Place.shapeMass,Place.legArm_comb]
    exact tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun k _ =>
      tendsto_finsetSum _ fun q _ => (h.cross p k q).const_mul _
  · simp only [Place.shapeMass,Place.armArm_comb]
    exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun p _ =>
      tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun q _ => (h.arms p q k l).const_mul _
  · exact absurd rfl hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
