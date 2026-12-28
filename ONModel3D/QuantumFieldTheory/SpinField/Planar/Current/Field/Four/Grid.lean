module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Separate

/-! The physical-time fourth moment on a family of lattice sites.
The grid is in the original lattice, even when the times themselves
are evaluated on a periodic cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian StatisticalMechanics.Susceptibility.Average
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)
  {B : Finset Site} {o : Site} {l L : ℕ} {Q : ℝ}

def sample (p : Site → V) (B : Finset Site) (l : ℕ) : Weight V :=
  ∑ x : Fin 4 → B, if NearLeg.separated l x then ∏ i, time (p (x i).val) else 0

omit [DecidableEq V] [Fintype V] in
theorem sample_apply (p : Site → V) (B : Finset Site) (l : ℕ) (q : Radius V) :
    sample p B l q = NearLeg.tuples B 4 l (fun x => time (p x) q) := by
  rw [sample,ContinuousMap.sum_apply,NearLeg.tuples]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rw [ContinuousMap.prod_apply]
  · rfl

theorem sample_bound (p : Site → V) (hl : 0 < l) (hQ : 0 ≤ Q)
    (hq : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, Spaced l {a,b,c,d} →
      quartic R (p a) (p b) (p c) (p d) ≤ Q) :
    expectation R (sample p B l) ≤ (B.card:ℝ)^4 * (48 * Q) := by
  rw [sample,map_sum]
  refine (Finset.sum_le_card_nsmul _ _ (48*Q) (fun x _ => ?_)).trans_eq ?_
  · split
    · next hx =>
      rw [Fin.prod_univ_four]
      refine time_four_bound R p _ _ _ _ fun i j k m he => ?_
      have hm : ∀ z ∈ ({i,j,k,m} : Multiset Site), z ∈ B := by
        rw [he]
        simp
      exact hq i (hm _ (by simp)) j (hm _ (by simp)) k (hm _ (by simp)) m (hm _ (by simp))
        (by rw [he]; exact spaced_tuple hl hx)
    · rw [map_zero]
      positivity
  · rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
      Nat.cast_pow]

omit [DecidableEq V] [Fintype V] in
theorem duration_apply (B : Finset Site) (p : Site → V) (q : Radius V) :
    duration B p q = ∑ x ∈ B, time (p x) q := by rw [duration,ContinuousMap.sum_apply]

theorem grid_bound (p : Site → V) (hl : 1 ≤ l) (hQ : 0 ≤ Q)
    (hB : B ⊆ Encounter.cube o (3*(L*l)))
    (hq : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, Spaced l {a,b,c,d} →
      quartic R (p a) (p b) (p c) (p d) ≤ Q) :
    expectation R (duration B p ^ 4) ≤
      8^4 * (∑ i : Fin 3 → Fin (3*L),
        expectation R (duration (NearLeg.window B o l i) p ^ 4)) +
      2^4 * ((B.card:ℝ)^4 * (48 * Q)) := by
  have he : duration B p ^ 4 ≤
      ((8:ℝ)^4) • (∑ i : Fin 3 → Fin (3*L), duration (NearLeg.window B o l i) p ^ 4) +
        ((2:ℝ)^4) • sample p B l := by
    intro q
    change (duration B p ^ 4) q ≤ (_ + _ : Weight V) q
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.sum_apply,ContinuousMap.pow_apply,duration,sample_apply]
    have ht := NearLeg.grid_step (f := fun x => time (p x) q)
      (fun x _ => time_nonneg _ _) hl hB 4
    norm_num at ht
    norm_num
    exact ht
  have ht := expectation_mono R he
  rw [map_add,map_smul,map_smul,map_sum,smul_eq_mul,smul_eq_mul] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sample_bound R p hl hQ hq) (by positivity)))

theorem trivial_bound (p : Site → V) (B : Finset Site) :
    expectation R (duration B p ^ 4) ≤ 2 * (B.card:ℝ)^4 := by
  have he : duration B p ^ 4 ≤ ((B.card:ℝ)^3) • duration B p := by
    intro q
    change (duration B p ^ 4) q ≤ (((B.card:ℝ)^3) • duration B p) q
    rw [ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul,show (4:ℕ) = 3+1 from rfl,
      pow_succ]
    have hn : 0 ≤ duration B p q := duration_nonneg B p q
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn ?_ 3) hn
    rw [duration_apply]
    simpa using Finset.sum_le_card_nsmul B (fun x => time (p x) q) 1 (fun x _ => time_le _ _)
  have ht := expectation_mono R he
  rw [map_smul,smul_eq_mul,duration_first] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul B _ (2:ℝ)
    (fun x _ => ?_)) (by positivity)).trans_eq ?_)
  · exact mul_le_of_le_one_right zero_le_two (StatisticalMechanics.PhaseDiagram.XY.Current.fourier_le_one _ _ _)
  · rw [nsmul_eq_mul]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
