module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Moved

/-! The inequality of star.md averaged over the stair of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L n : ℕ}

/-- The average of the two-point function with one residue at the origin. -/
def swayed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ)
    (P : Measure (Fin n → Space)) (R : ℕ) (k : Fin n) : ℝ := ∫ q, sway i j ν L ε R 0 (q k) ∂P

/-- The average of the three-point word with the middle at the origin. -/
def swept (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ)
    (P : Measure (Fin n → Space)) (R : ℕ) (k l : Fin n) : ℝ :=
  ∫ q, sweep i j ν L ε R 0 (q k) (q l) ∂P

theorem swept_comm (P : Measure (Fin n → Space)) (R : ℕ) (k l : Fin n) :
    swept i j ν L ε P R k l = swept i j ν L ε P R l k := by
  simp only [swept,sweep,fork_comm (p := (0:Space)) (R := R)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only
  rw [fork_comm,mul_comm ‖(0:Space) - q k‖]

theorem star_expect (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hS : Staged q₀ b κ δ ε L n) (u : Fin n → ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, (∑ k, u k) ^ 2 -
      2 * (∑ k, u k) * ∑ k, u k * swayed i j ν L ε (stair q₀ κ δ n) R k +
        ∑ k, ∑ l, (if k < l then 2 * (u k * u l) * swept i j ν L ε (stair q₀ κ δ n) R k l else 0) ≤ η := by
  have hgood := hS.steps.good n
  obtain ⟨M,hM,hu⟩ := sway_uniform h hij hf hS.pos L
  obtain ⟨M',hM',hu'⟩ := sweep_uniform h hij hf hS.pos L
  have mk (k : Fin n) : Measurable fun q : Fin n → Space => q k := measurable_pi_apply k
  have m1 (R : ℕ) (k : Fin n) : Measurable fun q : Fin n → Space => sway i j ν L ε R 0 (q k) :=
    measurable_sway L ε R measurable_const (mk k)
  have m2 (R : ℕ) (k l : Fin n) : Measurable fun q : Fin n → Space => sweep i j ν L ε R 0 (q k) (q l) :=
    measurable_sweep L ε R measurable_const (mk k) (mk l)
  let F (R : ℕ) (q : Fin n → Space) : ℝ := (∑ k, u k) ^ 2 -
    2 * (∑ k, u k) * ∑ k, u k * sway i j ν L ε R 0 (q k) +
      ∑ k, ∑ l, (if k < l then 2 * (u k * u l) * sweep i j ν L ε R 0 (q k) (q l) else 0)
  have m3 (R : ℕ) (k l : Fin n) : Measurable fun q : Fin n → Space =>
      if k < l then 2 * (u k * u l) * sweep i j ν L ε R 0 (q k) (q l) else 0 := by
    split_ifs
    · exact (m2 R k l).const_mul _
    · exact measurable_const
  have mF (R : ℕ) : Measurable (F R) := (measurable_const.sub ((Finset.measurable_sum _ fun k _ =>
    (m1 R k).const_mul _).const_mul _)).add (Finset.measurable_sum _ fun k _ =>
      Finset.measurable_sum _ fun l _ => m3 R k l)
  have bF : ∀ᶠ R in atTop, ∀ q ∈ {q | Stepped q₀ b κ δ q}, |F R q| ≤ (∑ k, u k) ^ 2 +
      |2 * ∑ k, u k| * (∑ k, |u k| * M) + ∑ k, ∑ l, |2 * (u k * u l)| * M' := by
    filter_upwards [hu,hu'] with R h1 h2 q hq
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      (abs_of_nonneg (sq_nonneg _)).le ?_)) ?_)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => ?_)) (abs_nonneg _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h1 _ _ (hS.wide hq (origin_nodup k))) (abs_nonneg _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      split_ifs with hkl
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h2 _ _ _ (hS.wide hq (origin_two_nodup hkl.ne)))
          (abs_nonneg _)
      · rw [abs_zero]
        positivity
  have h1 := expect_le (P := stair q₀ κ δ n) (S := {q | Stepped q₀ b κ δ q}) (F := F)
    (G := fun _ _ => 0) (M' := 0) hgood mF (fun _ => measurable_const) bF
    (.of_forall fun R q _ => by simp) (fun q hq η hη => by
      have h2 := posed_star h hij hf hS.pos (p := 0) (q := q)
        ((hq.posed hS.steps hS.pos hS.fine hS.box).sublist (List.Sublist.cons_cons _ (.cons _ (.refl _))))
          u hη
      exact h2.mono fun R hR => hR.trans_eq (zero_add η).symm) hη
  filter_upwards [h1,hu,hu'] with R h1 h2 h3
  have i1 (k : Fin n) : Integrable (fun q => u k * sway i j ν L ε R 0 (q k)) (stair q₀ κ δ n) :=
    (bounded_integrable (S := {q | Stepped q₀ b κ δ q}) (m1 R k) hgood
      fun q hq => h2 _ _ (hS.wide hq (origin_nodup k))).const_mul _
  have i2 (k l : Fin n) : Integrable (fun q => if k < l then 2 * (u k * u l) *
      sweep i j ν L ε R 0 (q k) (q l) else 0) (stair q₀ κ δ n) := by
    split_ifs with hkl
    · exact (bounded_integrable (S := {q | Stepped q₀ b κ δ q}) (m2 R k l) hgood
        fun q hq => h3 _ _ _ (hS.wide hq (origin_two_nodup hkl.ne))).const_mul _
    · exact integrable_zero _ _ _
  have i3 := (integrable_finsetSum Finset.univ fun k _ => i1 k).const_mul (2 * ∑ k, u k)
  have i4 := integrable_finsetSum Finset.univ fun k _ =>
    integrable_finsetSum Finset.univ fun l _ => i2 k l
  have h4 : ∫ q, F R q ∂stair q₀ κ δ n = (∑ k, u k) ^ 2 -
      2 * (∑ k, u k) * ∑ k, u k * swayed i j ν L ε (stair q₀ κ δ n) R k +
        ∑ k, ∑ l, (if k < l then 2 * (u k * u l) * swept i j ν L ε (stair q₀ κ δ n) R k l else 0) := by
    have j1 : Integrable (fun q : Fin n → Space => (∑ k, u k) ^ 2 -
        2 * (∑ k, u k) * ∑ k, u k * sway i j ν L ε R 0 (q k)) (stair q₀ κ δ n) :=
      (integrable_const _).sub i3
    simp only [F]
    rw [integral_add j1 i4,integral_sub (integrable_const _) i3,
      integral_const_mul,integral_finsetSum _ fun k _ => i1 k,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i2 k l]
    simp only [integral_const,probReal_univ,one_smul,integral_const_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => i2 k l]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [integral_const_mul]
      rfl
    · simp
  rw [h4] at h1
  simpa using h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
