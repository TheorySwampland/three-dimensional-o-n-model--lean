module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Absorb
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Infimum
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Coercivity

/-! The lower bound with the radii near each site kept away from zero,
uniform-phase-diagram/arm/lift.md, (4), for positive fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open MvPolynomial LeeYang PhaseDiagram Projection
open Plane (radius radius_nonneg split split_nonneg)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {S : Finset I} {d : ℕ} {k K : ℝ} {ψ : Poly I N}

/-- The sites near a site. -/
def near (u v : E → I) (J : E → ℝ) (i : I) : Finset I := by
  classical exact Finset.univ.filter (Near u v J i)

omit [Fintype E] in
theorem mem_near {i j : I} : j ∈ near u v J i ↔ Near u v J i j := by simp [near]

/-- Zero up to one half and one from three quarters. -/
def ramp (r : ℝ) : ℝ := min 1 (max 0 (4 * r - 2))

theorem ramp_nonneg (r : ℝ) : 0 ≤ ramp r := le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (r : ℝ) : ramp r ≤ 1 := min_le_left _ _

theorem ramp_mono : Monotone ramp := fun r s h =>
  min_le_min le_rfl (max_le_max le_rfl (by linarith only [h]))

theorem continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

theorem ramp_eq_zero {r : ℝ} (hr : r ≤ 1 / 2) : ramp r = 0 := by
  rw [ramp, max_eq_left (by linarith only [hr]), min_eq_right zero_le_one]

/-- The product of the ramps of the radii in a set of sites. -/
def cutoff (a b : Fin N) (T : Finset I) : C(I → Spin N, ℝ) :=
  ⟨fun σ => ∏ j ∈ T, ramp (radius a b (σ j)), continuous_finsetProd _ fun j _ =>
    continuous_ramp.comp ((Plane.continuous_radius a b).comp (continuous_apply j))⟩

omit [Fintype I] in
theorem cutoff_apply (T : Finset I) (σ : I → Spin N) :
    cutoff a b T σ = ∏ j ∈ T, ramp (radius a b (σ j)) := rfl

omit [Fintype I] in
theorem cutoff_nonneg (T : Finset I) (σ : I → Spin N) : 0 ≤ cutoff a b T σ :=
  Finset.prod_nonneg fun _ _ => ramp_nonneg _

omit [Fintype I] in
theorem cutoff_le_one (T : Finset I) (σ : I → Spin N) : cutoff a b T σ ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => ramp_nonneg _) fun _ _ => ramp_le_one _

omit [Fintype E] in
theorem cutoff_wide (σ : I → Spin N) {i : I} (hi : i ∈ S) (hw : i ∉ wide a b u v J S σ) :
    cutoff a b (near u v J i) σ = 0 := by
  rw [mem_wide] at hw
  push Not at hw
  obtain ⟨j, hj, hr⟩ := hw hi
  exact Finset.prod_eq_zero (mem_near.mpr hj) (ramp_eq_zero hr.le)

omit [Fintype I] in
/-- Each nonzero edge touches at most one site of an independent set. -/
theorem sum_star_le (hl : Local u v J h S d k K) {T : Finset I} (hT : T ⊆ S) {f : E → ℝ}
    (hf : ∀ e, 0 ≤ f e) : ∑ i ∈ T, ∑ e ∈ star u v J i, f e ≤ ∑ e, f e := by
  classical
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_univ_sum_of_nonneg hf
  · intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨hJ, h1⟩ := mem_star.mp he
    obtain ⟨-, h2⟩ := mem_star.mp he'
    have hi' := hT hi
    have hj' := hT hj
    refine hl.independent e hJ ?_
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.symm.trans h2) hij
    · exact ⟨h1 ▸ hi', h2 ▸ hj'⟩
    · exact ⟨h2 ▸ hj', h1 ▸ hi'⟩
    · exact absurd (h1.symm.trans h2) hij

/-- The constant after the absorption. -/
def share (N : ℕ+) (d : ℕ) (k K c : ℝ) : ℝ := min c (cost N d k K)⁻¹ / 2

theorem share_pos {k K c : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hc : 0 < c) : 0 < share N d k K c :=
  half_pos (lt_min hc (inv_pos.mpr (cost_pos hk hK)))

/-- The circle lower bound with parameters fixed. -/
def CircleAt (u v : E → I) (d : ℕ) (k K c : ℝ) : Prop :=
  ∀ (A : E → ℝ) (g : I → ℝ) (T : Finset I), Local u v A g T d k K → ∀ x : I → ℝ,
    c * ∑ i ∈ T, circleMean u v A g (fun z => XY.re (z i * z i)) * x i ^ 2 ≤
      (∑ i, x i * circleMean u v A g fun z => XY.re (z i)) ^ 2 -
        ∑ i, ∑ j, x i * x j * circleMean u v A g fun z => XY.re (z i * z j)

variable [DecidableEq I]

theorem point_le (hab : a ≠ b) (hl : Local u v J h S d k K) (hk : 0 < k) (hK : 0 ≤ K) {c : ℝ}
    (hc0 : 0 < c) (hc : CircleAt u v d (k / 4) K c) (x : I → ℝ) (σ : I → Spin N) :
    share N d k K c * ∑ i ∈ S, cutoff a b (near u v J i) σ * split a b u v J h σ i i * x i ^ 2 ≤
      gap a b u v J h σ (fun i => x i + ev (shift a b u v J 0 ψ i) σ) +
        rest hab u v J h 0 ψ σ := by
  classical
  let W := wide a b u v J S σ
  let g (i : I) := ev (shift a b u v J 0 ψ i) σ
  let p (i : I) := split a b u v J h σ i i
  have hp (i : I) : 0 ≤ p i := split_nonneg hl.coupling_nonneg hl.field_nonneg σ i i
  have hW : W ⊆ S := fun i hi => (mem_wide.mp hi).1
  have h1 : ∑ i ∈ S, cutoff a b (near u v J i) σ * p i * x i ^ 2 ≤ ∑ i ∈ W, p i * x i ^ 2 := by
    rw [← Finset.sum_subset hW fun i hi hn => by rw [cutoff_wide σ hi hn, zero_mul, zero_mul]]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_of_le_one_left (hp i) (cutoff_le_one _ σ)
  have h2 := gap_ge (a := a) (b := b) hl hc σ fun i => x i + g i
  have hC := cost_pos (N := N) (d := d) hk hK
  have h3 : ∑ i ∈ W, p i * g i ^ 2 ≤ cost N d k K * rest hab u v J h 0 ψ σ := by
    let T (e : E) := J e * split a b u v J h σ (u e) (v e) * jump a b u v ψ σ e
    have hT (e : E) : 0 ≤ T e := mul_nonneg (mul_nonneg (hl.coupling_nonneg e)
      (split_nonneg hl.coupling_nonneg hl.field_nonneg σ _ _)) (jump_nonneg σ e)
    refine (Finset.sum_le_sum fun i hi => shift_le (ψ := ψ) hl hk hK σ hi).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [Finset.sum_add_distrib]
    refine le_trans (add_le_add ?_ (sum_star_le hl hW hT))
      (rest_ge hab hl.coupling_nonneg hl.field_nonneg σ)
    exact Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hp i) (hess_nonneg σ i i)
  have h4 : ∑ i ∈ W, p i * x i ^ 2 ≤
      2 * ∑ i ∈ W, p i * (x i + g i) ^ 2 + 2 * ∑ i ∈ W, p i * g i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 : x i ^ 2 ≤ 2 * (x i + g i) ^ 2 + 2 * g i ^ 2 := by
      nlinarith only [sq_nonneg (x i + 2 * g i)]
    exact (mul_le_mul_of_nonneg_left h5 (hp i)).trans_eq (by ring)
  have hs := (share_pos (N := N) (d := d) hk hK hc0).le
  have h6 : share N d k K c * 2 ≤ c := by
    rw [share, div_mul_cancel₀ _ two_ne_zero]
    exact min_le_left _ _
  have h7 : share N d k K c * 2 ≤ (cost N d k K)⁻¹ := by
    rw [share, div_mul_cancel₀ _ two_ne_zero]
    exact min_le_right _ _
  have hA : 0 ≤ ∑ i ∈ W, p i * (x i + g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hB : 0 ≤ ∑ i ∈ W, p i * g i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have h8 := mul_le_mul_of_nonneg_right h6 hA
  have h9 := mul_le_mul_of_nonneg_right h7 hB
  have h10 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hC.le)
  rw [inv_mul_cancel_left₀ hC.ne'] at h10
  have h11 := mul_le_mul_of_nonneg_left (h1.trans h4) hs
  change share N d k K c * ∑ i ∈ S, cutoff a b (near u v J i) σ * p i * x i ^ 2 ≤ _
  linarith only [h2, h8, h9, h10, h11]

/-- The lower bound with the radii kept. -/
theorem full_ge_cutoff (hab : a ≠ b) (hl : Local u v J h S d k K) (hk : 0 < k) (hK : 0 ≤ K)
    {c r : ℝ} (hc0 : 0 < c) (hc : CircleAt u v d (k / 4) K c) (hr : 0 < r) (hh : ∀ i, r ≤ h i)
    (x : I → ℝ) :
    share N d k K c * ∑ i ∈ S, mass (act a u v J h 0)
        (cutoff a b (near u v J i) * splitC hab (act a u v J h 0) i i) * x i ^ 2 ≤
      partition (ev (act a u v J h 0)) * full a b (ev (act a u v J h 0)) x := by
  let A := act a u v J h 0
  have hz := zero_mem (visible I a b)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨ψ, -, ht⟩ := exists_trial hab hz (coercive_act hab hz hl.coupling_nonneg hr hh) x hε
  refine lt_of_le_of_lt ?_ ht
  let L : C(I → Spin N, ℝ) := share N d k K c • ∑ i ∈ S,
    x i ^ 2 • (cutoff a b (near u v J i) * splitC hab A i i)
  have hL : mass A L = share N d k K c * ∑ i ∈ S, mass A
      (cutoff a b (near u v J i) * splitC hab A i i) * x i ^ 2 := by
    simp only [L, map_smul, mass_sum, smul_eq_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  rw [← hL, trial, ← mass_add]
  refine mass_mono A fun σ => ?_
  have hp := point_le (ψ := ψ) hab hl hk hK hc0 hc x σ
  rw [ContinuousMap.add_apply, crossC_apply hab hz]
  simp only [Pi.add_apply, ev_add, ev_C]
  refine le_trans (le_of_eq ?_) hp
  simp only [L, ContinuousMap.smul_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
    smul_eq_mul, splitC, A, condition_pairing hab hz]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
