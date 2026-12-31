module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost.Price
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost.Tail
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Energy

/-! A random bound on local prices gives the uniform resistance estimate.
At each site one successful level controls every test. The finite intersection
of these full-measure events is taken before choosing the test function. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost

open MeasureTheory

private theorem nonneg {T : Type} [AddCommGroup T] [Fintype T] {β h : ℝ}
    {m : T → ℝ} {M : T → T → ℝ} (hβ : 0 < β) (hh : 0 < h) (hm : ∀ i, 0 ≤ m i)
    (hM : ∀ i j, 0 ≤ M i j) (p : Site →+ T) (w : T → ℝ) :
    0 ≤ Radial.energy β h p m M w :=
  add_nonneg (mul_nonneg hh.le (Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)))
    (mul_nonneg hβ.le (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (hM i _) (sq_nonneg _)))

theorem result (J : ℕ) {β Z C A : ℝ} (hβ : 0 < β) (hZ : 0 < Z)
    (hC : 0 < C) (hA : 0 < A) :
    ∃ K > (0:ℝ), ∀ {Ω T : Type} [MeasurableSpace Ω] [AddCommGroup T] [Fintype T]
      [DecidableEq T] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Site →+ T)
      (h : ℝ) (m : Ω → T → ℝ) (M : Ω → T → T → ℝ) (P : Ω → T → T)
      (Good : Ω → T → ℕ → Prop), 0 < h →
      (∀ σ i, 0 ≤ m σ i) → (∀ σ i j, 0 ≤ M σ i j) → (∀ σ i j, M σ i j = M σ j i) →
      (∀ i j, MeasurableSet {σ | P σ i = j}) →
      (∀ i n, MeasurableSet {σ | Good σ i n}) →
      (∀ i n, μ.real {σ | ¬ Good σ i n} ≤ A * Real.exp (-(16*Z*n))) →
      (∀ σ i n, Good σ i n → ∀ w, price h p (m σ) (P σ) w i ≤
        C * Real.exp (4*Z*n) * Route.energy h p (m σ) (M σ) w J i) →
      Radial.Resistance μ β h p m M K := by
  obtain ⟨B,hB,hbound⟩ := tail hZ hC hA
  let F : ℝ := (box J).card * (1 + 2/β)
  refine ⟨max B F,hB.trans_le (le_max_left ..),?_⟩
  intro Ω T _ _ _ _ μ _ p h m M P Good hh hm hM hs hP hg ht hw
  choose D hp hd hi he ha using fun i => hbound μ (fun σ => Good σ i) (hg i) (ht i)
  refine ⟨fun σ i => D i σ,P,fun σ i => hp i σ,hd,hi,
    fun i => (he i).trans (le_max_left ..),hP,?_⟩
  have hall : ∀ᵐ σ ∂μ, ∀ i, ∃ n, Good σ i n ∧ C * Real.exp (4*Z*n) ≤ D i σ :=
    ae_all_iff.mpr ha
  filter_upwards [hall] with σ hσ w
  rw [total]
  refine le_trans ?_ ((Route.energy_sum hβ hh (hm σ) (hM σ) (hs σ) p w J).trans
    (mul_le_mul_of_nonneg_right (le_max_right B F) (nonneg hβ hh (hm σ) (hM σ) p w)))
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨n,hn,hdn⟩ := hσ i
  rw [div_le_iff₀ (hp i σ),mul_comm _ (D i σ)]
  exact (hw σ i n hn w).trans (mul_le_mul_of_nonneg_right hdn
    (Route.energy_nonneg hh (hm σ) (hM σ) p w J i))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost
