module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Field

/-! The matrix of the transverse two-point function minus the covariance along
the field is positive semidefinite, and at an independent set with local
bounds it dominates the diagonal second moments,
uniform-phase-diagram/arm/lift.md, (1). The argument needs only two
different axes, so it covers every number of components from two on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open MeasureTheory MvPolynomial LeeYang PhaseDiagram Projection

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {S : Finset I} {d : ℕ} {k K : ℝ}

theorem energy_eq (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) :
    ev (act a u v J h 0) = Plane.energy a u v J h (0 : (I → Spin N) → ℝ) :=
  funext fun σ => by
    have h0 : ev (0 : Poly I N) = (0 : (I → Spin N) → ℝ) := funext ev_zero
    rw [ev_act, h0]

omit [Fintype I] in
theorem Local.mono (hl : Local u v J h S d k K) {K' : ℝ} (hK : K ≤ K') :
    Local u v J h S d k K' :=
  { hl with
    upper := fun i hi j hj e he => (hl.upper i hi j hj e he).trans hK
    field := fun i hi j hj => (hl.field i hi j hj).trans hK }

omit [Fintype I] in
theorem Local.add_field (hl : Local u v J h S d k K) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Local u v J (fun i => h i + δ) S d k (K + 1) :=
  { hl with
    field_nonneg := fun i => add_nonneg (hl.field_nonneg i) hδ
    upper := fun i hi j hj e he => (hl.upper i hi j hj e he).trans (by linarith only)
    field := fun i hi j hj => add_le_add (hl.field i hi j hj) hδ1 }

/-- The positive semidefinite part of the statement needs no local bound. -/
theorem full_nonneg (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (x : I → ℝ) :
    0 ≤ full a b (Plane.energy a u v J h 0) x := by
  classical
  have h1 := le_of_field (f := fun _ => 0) (g := fun δ =>
    full a b (Plane.energy a u v J (fun i => h i + δ) 0) x) continuous_const
      (continuous_full x) fun δ hδ _ => ?_
  · simpa only [add_zero] using h1
  · have hz := zero_mem (visible I a b)
    have hh' (i : I) : 0 ≤ h i + δ := add_nonneg (hh i) hδ.le
    rw [← energy_eq]
    let S := act a u v J (fun i => h i + δ) 0
    refine nonneg_of_mul_nonneg_right (a := partition (ev S)) ?_
      (LeeYang.partition_pos (continuous_ev S))
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨ψ, -, ht⟩ := exists_trial hab hz (coercive_act hab hz hJ hδ
      fun i => le_add_of_nonneg_left (hh i)) x hε
    refine lt_of_le_of_lt ?_ ht
    rw [trial, ← mass_add, mass_apply]
    refine integral_nonneg fun σ => mul_nonneg ?_ (Real.exp_pos _).le
    rw [ContinuousMap.add_apply, crossC_apply hab hz]
    refine add_nonneg (gap_nonneg hJ hh' σ _) (le_trans ?_ (rest_ge hab hJ hh' σ))
    exact add_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (Plane.split_nonneg hJ hh' σ i i)
        (hess_nonneg σ i i))
      (Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hJ e)
        (Plane.split_nonneg hJ hh' σ _ _)) (jump_nonneg σ e))

/-- The transverse two-point function dominates the covariance along the field. -/
theorem covariance_le (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (x : I → ℝ) :
    ∑ i, ∑ j, x i * x j * covariance (Plane.energy a u v J h 0) (fun σ : I → Spin N => (σ i).val a)
        (fun σ => (σ j).val a) ≤
      ∑ i, ∑ j, x i * x j *
        mean (Plane.energy a u v J h 0) (fun σ => (σ i).val b * (σ j).val b) := by
  have hf := full_nonneg (u := u) (v := v) hab hJ hh x
  have hW : Continuous (Plane.energy a u v J h (0 : (I → Spin N) → ℝ)) :=
    Plane.continuous_energy continuous_const
  rw [full_eq hW] at hf
  simp only [mul_sub, Finset.sum_sub_distrib] at hf
  simp only [covariance, mul_sub, Finset.sum_sub_distrib]
  linarith only [hf]

/-- The number of sites near a site. -/
theorem card_near (hl : Local u v J h S d k K) {i : I} (hi : i ∈ S) :
    (near u v J i).card ≤ 2 * d + 1 := by
  classical
  have hs : near u v J i ⊆ insert i ((star u v J i).image u ∪ (star u v J i).image v) := by
    intro j hj
    rcases mem_near.mp hj with hj | ⟨e, he, hj⟩
    · exact Finset.mem_insert.mpr (Or.inl hj)
    · refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
      rcases hj with hj | hj
      · exact Or.inr (Finset.mem_image.mpr ⟨e, mem_star.mpr ⟨he, Or.inl hj.1⟩, hj.2⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨e, mem_star.mpr ⟨he, Or.inr hj.2⟩, hj.1⟩)
  have hd := hl.degree i hi i (Near.refl i)
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_insert_le i ((star u v J i).image u ∪ (star u v J i).image v)
  have h3 := Finset.card_union_le ((star u v J i).image u) ((star u v J i).image v)
  have h4 := Finset.card_image_le (s := star u v J i) (f := u)
  have h5 := Finset.card_image_le (s := star u v J i) (f := v)
  omega

/-- The share of the second moment kept by the cutoff. -/
def kept (d : ℕ) (K p : ℝ) : ℝ := (p / Real.exp (2 * (d * K))) ^ (2 * d + 1)

theorem mass_cutoff_ge (hab : a ≠ b) (hl : Local u v J h S d k K) (hK : 0 ≤ K) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ ∫ s, ramp (Plane.radius a b s) ∂sphereLaw N) {i : I} (hi : i ∈ S) :
    kept d K p * mass (act a u v J h 0) (splitC hab (act a u v J h 0) i i) ≤
      mass (act a u v J h 0) (cutoff a b (near u v J i) * splitC hab (act a u v J h 0) i i) := by
  classical
  have h1 := integral_cutoff_ge (u := u) (v := v) (h := h) hl.coupling_nonneg hl.field_nonneg i hp0 hp
    (near u v J i) fun j hj => hl.strength hK hi (mem_near.mp hj)
  rw [mass_split hab i (cutoff_visible hab _)]
  refine le_trans ?_ h1
  have h2 := mass_split (u := u) (v := v) (J := J) (h := h) hab i
    (G := (1 : C(I → Spin N, ℝ))) fun _ _ => rfl
  simp only [one_mul, ContinuousMap.one_apply] at h2
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun σ =>
    mul_nonneg (numer_nonneg hl.coupling_nonneg hl.field_nonneg i σ) (Real.exp_pos _).le)
  have hr : ∫ s, ramp (Plane.radius a b s) ∂sphereLaw N ≤ 1 := by
    have hc : Continuous fun s : Spin N => ramp (Plane.radius a b s) :=
      continuous_ramp.comp (Plane.continuous_radius a b)
    exact (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const (1 : ℝ)) fun s => ramp_le_one _).trans_eq (by simp)
  have hdK : 0 ≤ 2 * (d * K) := by positivity
  refine pow_le_pow_of_le_one (by positivity) ?_ (card_near hl hi)
  exact div_le_one_of_le₀ ((hp.trans hr).trans (Real.one_le_exp hdK)) (Real.exp_pos _).le

/-- The lower bound with all constants fixed and a positive field. -/
theorem full_ge (hab : a ≠ b) (hl : Local u v J h S d k K) (hk : 0 < k) (hK : 0 ≤ K)
    {c r p : ℝ} (hc0 : 0 < c) (hc : CircleAt u v d (k / 4) K c) (hr : 0 < r) (hh : ∀ i, r ≤ h i)
    (hp0 : 0 < p) (hp : p ≤ ∫ s, ramp (Plane.radius a b s) ∂sphereLaw N) (x : I → ℝ) :
    share N d k K c * kept d K p * ∑ i ∈ S, mean (Plane.energy a u v J h 0)
        (fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2) * x i ^ 2 ≤
      full a b (Plane.energy a u v J h 0) x := by
  classical
  let A := act a u v J h 0
  have hz := LeeYang.partition_pos (continuous_ev A)
  have h1 := full_ge_cutoff hab hl hk hK hc0 hc hr hh x
  rw [← energy_eq]
  refine le_of_mul_le_mul_left (le_trans ?_ h1) hz
  have hs := (share_pos (N := N) (d := d) hk hK hc0).le
  have h2 (i : I) : mass A (splitC hab A i i) = partition (ev A) *
      mean (ev A) (fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2) := by
    refine (mass_condition_one hab A (pairing a b i i)).trans (congrArg _ (congrArg _ ?_))
    funext σ
    rw [pairing, ev_sub, ev_mul, ev_mul]
    simp only [ev_X]
    ring
  rw [show partition (ev A) * (share N d k K c * kept d K p * ∑ i ∈ S, mean (ev A)
      (fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2) * x i ^ 2) = share N d k K c *
        ∑ i ∈ S, kept d K p * mass A (splitC hab A i i) * x i ^ 2 by
    simp only [h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hs
  exact mul_le_mul_of_nonneg_right (mass_cutoff_ge hab hl hK hp0 hp hi) (sq_nonneg _)

/-- The diagonal lower bound passes from the circle to every number of components. -/
theorem spin_bound (hC : CircleBound) (N : ℕ+) : SpinBound N := by
  intro d k K hk
  let K' := max K 0 + 1
  have hK' : 0 ≤ K' := add_nonneg (le_max_right _ _) zero_le_one
  obtain ⟨c, hc0, hc⟩ := hC d (k / 4) K' (by positivity)
  obtain ⟨p, hp0, hp⟩ := exists_ramp N
  refine ⟨share N d k K' c * kept d K' p, mul_pos (share_pos hk hK' hc0) ?_, ?_⟩
  · exact pow_pos (div_pos hp0 (Real.exp_pos _)) _
  intro I E _ _ u v J h S hl a b hab x
  have hW : Continuous (Plane.energy a u v J h (0 : (I → Spin N) → ℝ)) :=
    Plane.continuous_energy continuous_const
  rw [← full_eq hW]
  have hq (i : I) : Continuous fun σ : I → Spin N => (σ i).val a ^ 2 - (σ i).val b ^ 2 := by
    have hv (l : Fin N) : Continuous fun σ : I → Spin N => (σ i).val l :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply i))
    exact ((hv a).pow 2).sub ((hv b).pow 2)
  have h1 := le_of_field (f := fun δ => share N d k K' c * kept d K' p * ∑ i ∈ S,
      mean (Plane.energy a u v J (fun i => h i + δ) 0)
        (fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2) * x i ^ 2)
    (g := fun δ => full a b (Plane.energy a u v J (fun i => h i + δ) 0) x)
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_mean (hq i)).mul continuous_const)) (continuous_full x) fun δ hδ hδ1 => ?_
  · simpa only [add_zero] using h1
  · exact full_ge hab ((hl.mono (le_max_left K 0)).add_field hδ.le hδ1) hk hK' hc0
      (hc I E u v) hδ (fun i => le_add_of_nonneg_left (hl.field_nonneg i)) hp0 (hp a b hab) x

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
