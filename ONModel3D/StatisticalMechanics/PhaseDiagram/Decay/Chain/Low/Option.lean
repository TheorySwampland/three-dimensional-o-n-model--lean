module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Floor

/-! The optional labels of nullcone/diagram.md (3) may be confined to an arbitrary
even subset. We use the polynomial argument of `Selector.Circle.pack_le`, keeping every
ordinary label fixed and setting the unused optional weights to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ}

open Selector.Circle
open Metric

variable {I E ι : Type} [Fintype I] [Fintype E] [Fintype ι] {u v : E → I} {J : E → ℝ}

/-- Removing optional labels by sending their weights to zero. -/
theorem offer_nonneg_weight (hJ : ∀ e, 0 ≤ J e) {f : ι → Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) (x : ι → I) {c : ι → ℝ}
    (hc : ∀ k, 0 ≤ c k) (h0 : offer u v J (fun k => Selector.Circle.null i (f k)) x c 0 0 ≠ 0)
    {t : ℂ} (ht : 0 < t.re) : offer u v J (fun k => Selector.Circle.null i (f k)) x c 0 t ≠ 0 := by
  let G (r : ℝ) (t : ℂ) := offer u v J (fun k => Selector.Circle.null i (f k)) x (fun k => c k + r) 0 t
  have hG : Continuous fun p : ℝ × ℂ => G p.1 p.2 := by
    simp only [G,offer_expand]
    refine continuous_finsetSum _ fun S _ => ?_
    exact (continuous_snd.pow _).mul ((continuous_finsetProd _ fun k _ =>
      Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).mul continuous_const)
  have he : G 0 = offer u v J (fun k => Selector.Circle.null i (f k)) x c 0 := by funext z; simp [G]
  rw [← he] at h0 ⊢
  refine LeeYang.limit_ne_zero (U := {z : ℂ | 0 < z.re})
    (isOpen_lt continuous_const Complex.continuous_re) (fun m => ?_) (fun ρ _ =>
      Graph.Source.uniform_zero (G := G) hG tendsto_one_div_add_atTop_nhds_zero_nat ρ)
    (.of_forall fun m z hz => ?_) h0 ht
  · simp only [G,offer_expand]
    exact Differentiable.fun_sum fun S _ => (differentiable_id.pow _).mul_const _
  · refine offer_ne_zero hJ hf x (fun k => add_pos_of_nonneg_of_pos (hc k)
      Nat.one_div_pos_of_nat) ?_ hz
    simpa [G,offer] using h0

variable [LinearOrder ι] [DecidableEq I]

open Polynomial in
/-- A second label at every site of the chosen subset. -/
theorem pack_optional (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f : ι → Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) (x : ι → I) {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k)
    (D : Finset ι) (hz : ∀ k ∉ D, c k = 0)
    {a : ℕ} (ha : 1 ≤ a) (hι : Even (Fintype.card ι)) (hD : D.card = 2 * a)
    (h0 : 0 < pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ ∅) :
    (∏ k ∈ D, c k) * pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ D /
        pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ ∅ ≤
      ((∑ S ∈ D.powersetCard 2, (∏ k ∈ S, c k) *
        pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ S) /
          (a * pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ ∅)) ^ a := by
  set W := pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ with hW
  have hn (S : Finset ι) : 0 ≤ (∏ k ∈ S, c k) * W S := mul_nonneg
    (Finset.prod_nonneg fun k _ => hc k) (wire_nonneg h hJ (fun _ _ => (skew_bounds (hf _)
      (hf _)).1) _ _)
  let P : Finset (Finset ι) := D.powerset.filter fun S => Even S.card
  let A : ℝ[X] := ∑ S ∈ P, C ((∏ k ∈ S, c k) * W S) * X ^ (S.card / 2)
  have hco (n : ℕ) : A.coeff n = ∑ S ∈ D.powersetCard (2 * n), (∏ k ∈ S, c k) * W S := by
    simp only [A, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
    simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,⟨m, hm⟩⟩, hn⟩
      exact ⟨hs,by omega⟩
    · rintro ⟨hs,hS⟩
      exact ⟨⟨hs,⟨n, by omega⟩⟩, by omega⟩
  have h2 : A.coeff 0 = W ∅ := by
    rw [hco, mul_zero, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, one_mul]
  have h3 : A.coeff a = (∏ k ∈ D, c k) * W D := by
    rw [hco, ← hD, Finset.powersetCard_self, Finset.sum_singleton]
  have hoff (t : ℂ) : offer u v J (fun k => Selector.Circle.null i (f k)) x c 0 t = aeval (t ^ 2) A := by
    rw [offer_expand]
    simp only [A, map_sum, P, Finset.sum_filter]
    refine Eq.trans (Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ D)) ?_).symm ?_
    · intro S _ hS
      obtain ⟨k,hk,hk'⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr hS)
      rw [Finset.prod_eq_zero hk (by simp [hz _ hk']),zero_mul,mul_zero]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [average_look, mom_pack h hJ fun k l => null_dot i (f k) (f l)]
    split_ifs with hS
    · obtain ⟨m, hm⟩ := hS
      rw [map_mul, aeval_C, map_pow, aeval_X, ← pow_mul, show 2 * (S.card / 2) = S.card by omega,
        mul_comm]
      simp [hW]
    · have h4 : pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ S = 0 := wire_odd hJ _ _ (by
        rw [card_seats, Finset.card_univ]
        exact hι.add_odd (Nat.not_even_iff_odd.mp hS))
      rw [h4]
      simp
  have h5 := Graph.coeff_le (A := A) (k := a) (by rwa [h2]) (fun n => by
    rw [hco]
    exact Finset.sum_nonneg fun S _ => hn S) (natDegree_sum_le_of_forall_le _ _ fun S hS =>
      (natDegree_C_mul_X_pow_le _ _).trans (by
        have := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
        omega)) ha fun z hz => by
    obtain ⟨t, ht, rfl⟩ := exists_right hz
    rw [← hoff]
    refine offer_nonneg_weight hJ hf x hc ?_ ht
    rw [hoff, zero_pow two_ne_zero, ← coeff_zero_eq_aeval_zero' (A := ℂ), h2]
    exact Complex.ofReal_ne_zero.mpr h0.ne'
  rwa [h2, h3, hco, mul_one] at h5


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
