module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Wire
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Root

/-! The mean of double labels of null directions at all sites against the means with at most
two of them, nullcone/diagram.md (3). Every site has one fixed label, and the second labels
are the optional ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set Function
open Graph.Bridge

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype ι] [LinearOrder ι]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {S : Finset ι}

/-- One label at the sites of `s` and a second one at the sites of `S`. -/
def seats (s S : Finset ι) : Finset (ι ×ₗ Bool) :=
  Finset.univ.filter fun p => (ofLex p).1 ∈ if (ofLex p).2 then S else s

theorem prod_seats {M : Type} [CommMonoid M] (s S : Finset ι) (g : ι → M) :
    ∏ p ∈ seats s S, g (ofLex p).1 = (∏ k ∈ s, g k) * ∏ k ∈ S, g k := by
  have h1 : ∏ p ∈ seats s S, g (ofLex p).1 =
      ∏ p : ι × Bool, if p.1 ∈ (if p.2 then S else s) then g p.1 else 1 := by
    rw [seats, Finset.prod_filter]
    exact Fintype.prod_equiv ofLex _ _ fun p => rfl
  rw [h1, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.univ_inter, mul_comm]

theorem card_seats (s S : Finset ι) : (seats s S).card = s.card + S.card := by
  have h := prod_seats s S fun _ => (2 : ℕ)
  rw [Finset.prod_const, Finset.prod_const, Finset.prod_const, ← pow_add] at h
  exact Nat.pow_right_injective le_rfl h

/-- The mean of one label at the sites of `s` and a second one at the sites of `S`. -/
def pack (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (r : ι → ι → ℝ) (x : ι → I)
    (s S : Finset ι) : ℝ :=
  wire u v hJ i j (fun p q : ι ×ₗ Bool => r (ofLex p).1 (ofLex q).1) (fun p => x (ofLex p).1)
    (seats s S)

theorem mom_pack (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {r : ι → ι → ℝ} {w : ι → Fin N → ℂ}
    (hw : ∀ k l, w k ⬝ᵥ w l = (r k l : ℂ)) (x : ι → I) (s S : Finset ι) :
    mom u v J (legs w x s * legs w x S) 1 = (pack u v hJ i j r x s S : ℂ) := by
  rw [pack, ← mom_legs (w := fun p : ι ×ₗ Bool => w (ofLex p).1) h hJ fun p q => hw _ _]
  refine congrArg (fun F => mom u v J F 1) ?_
  exact (prod_seats s S fun k => leg (w k) (x k)).symm

theorem pack_univ (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {r : ι → ι → ℝ} {w : ι → Fin N → ℂ}
    (hw : ∀ k l, w k ⬝ᵥ w l = (r k l : ℂ)) (x : ι → I) :
    mom u v J (pairs w x Finset.univ) 1 = (pack u v hJ i j r x Finset.univ Finset.univ : ℂ) := by
  rw [← mom_pack h hJ hw]
  refine congrArg (fun F => mom u v J F 1) ?_
  simp only [pairs, legs, sq, Finset.prod_mul_distrib]

omit [DecidableEq I] [LinearOrder ι] in
theorem average_look (w : ι → Fin N → ℂ) (x : ι → I) (S : Finset ι) :
    (Graph.Source.average u v J fun σ => (∏ k, (0 + look (w k) (x k) σ)) *
      ∏ k ∈ S, look (w k) (x k) σ) = mom u v J (legs w x Finset.univ * legs w x S) 1 := by
  rw [mom_one]
  refine congrArg _ (funext fun σ => ?_)
  simp only [legs, leg, look, map_mul, map_prod, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
    zero_add]

/-- A square root in the right half plane. -/
theorem exists_right {z : ℂ} (hz : 0 < z.im) : ∃ t : ℂ, 0 < t.re ∧ t ^ 2 = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  have h1 : w.re ≠ 0 := fun h => by
    rw [← hw, sq, Complex.mul_im, h] at hz
    simp at hz
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨-w, by simpa using h, by rw [neg_sq, hw]⟩
  · exact ⟨w, h, hw⟩

open Polynomial in
/-- The double labels at all sites against the words with at most two of them. -/
theorem pack_le (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f : ι → Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) (x : ι → I) {c : ι → ℝ} (hc : ∀ k, 0 < c k)
    {a : ℕ} (ha : 1 ≤ a) (hι : Fintype.card ι = 2 * a)
    (h0 : 0 < pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ ∅) :
    (∏ k, c k) * pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ Finset.univ /
        pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ ∅ ≤
      ((∑ S ∈ Finset.univ.powersetCard 2, (∏ k ∈ S, c k) *
        pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ S) /
          (a * pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ ∅)) ^ a := by
  set W := pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ with hW
  have hn (S : Finset ι) : 0 ≤ (∏ k ∈ S, c k) * W S := mul_nonneg
    (Finset.prod_nonneg fun k _ => (hc k).le) (wire_nonneg h hJ (fun _ _ => (skew_bounds (hf _)
      (hf _)).1) _ _)
  let P : Finset (Finset ι) := (Finset.univ : Finset ι).powerset.filter fun S => Even S.card
  let A : ℝ[X] := ∑ S ∈ P, C ((∏ k ∈ S, c k) * W S) * X ^ (S.card / 2)
  have hco (n : ℕ) : A.coeff n = ∑ S ∈ Finset.univ.powersetCard (2 * n), (∏ k ∈ S, c k) * W S := by
    simp only [A, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
    simp only [P, Finset.mem_filter, Finset.powerset_univ, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨⟨m, hm⟩, hn⟩
      omega
    · intro hS
      exact ⟨⟨n, by omega⟩, by omega⟩
  have h2 : A.coeff 0 = W ∅ := by
    rw [hco, mul_zero, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, one_mul]
  have h3 : A.coeff a = (∏ k, c k) * W Finset.univ := by
    rw [hco, ← hι, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton]
  have hoff (t : ℂ) : offer u v J (fun k => null i (f k)) x c 0 t = aeval (t ^ 2) A := by
    rw [offer_expand]
    simp only [A, map_sum, P, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [average_look, mom_pack h hJ fun k l => null_dot i (f k) (f l)]
    split_ifs with hS
    · obtain ⟨m, hm⟩ := hS
      rw [map_mul, aeval_C, map_pow, aeval_X, ← pow_mul, show 2 * (S.card / 2) = S.card by omega,
        mul_comm]
      simp [hW]
    · have h4 : pack u v hJ i j (fun k l => skew i (f k) (f l)) x Finset.univ S = 0 := wire_odd hJ _ _ (by
        rw [card_seats, Finset.card_univ, hι]
        exact (even_two_mul a).add_odd (Nat.not_even_iff_odd.mp hS))
      rw [h4]
      simp
  have h5 := Graph.coeff_le (A := A) (k := a) (by rwa [h2]) (fun n => by
    rw [hco]
    exact Finset.sum_nonneg fun S _ => hn S) (natDegree_sum_le_of_forall_le _ _ fun S _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by
        have := S.card_le_univ
        omega)) ha fun z hz => by
    obtain ⟨t, ht, rfl⟩ := exists_right hz
    rw [← hoff]
    refine offer_ne_zero hJ hf x hc ?_ ht
    rw [hoff, zero_pow two_ne_zero, ← coeff_zero_eq_aeval_zero' (A := ℂ), h2]
    exact Complex.ofReal_ne_zero.mpr h0.ne'
  rwa [h2, h3, hco, mul_one] at h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
