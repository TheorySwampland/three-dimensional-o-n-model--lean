module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Option

/-! The optional-subset inequality in the boundary state, in both the original and
the radius-dependent units of the magnetic and tensor labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n a : ℕ} {f : Fin n → Fin N → ℝ}

open Selector
open Selector.Circle (tendsto_pack strength)

theorem read_optional (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (x : Fin n → Site) {c : Fin n → ℝ}
    (hc : ∀ k, 0 ≤ c k) (D : Finset (Fin n)) {a : ℕ} (ha : 1 ≤ a) (hn : Even n) (hD : D.card = 2 * a)
    (h0 : 0 < (Circle.read ν (fun k => Circle.null i (f k)) x Finset.univ ∅).re) :
    (∏ k ∈ D, c k) * (Circle.read ν (fun k => Circle.null i (f k)) x Finset.univ D).re /
        (Circle.read ν (fun k => Circle.null i (f k)) x Finset.univ ∅).re ≤
      ((∑ S ∈ D.powersetCard 2, (∏ k ∈ S, c k) *
        (Circle.read ν (fun k => Circle.null i (f k)) x Finset.univ S).re) /
          (a * (Circle.read ν (fun k => Circle.null i (f k)) x Finset.univ ∅).re)) ^ a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ht (S : Finset (Fin n)) := tendsto_pack h hij f x Finset.univ S
  refine le_of_tendsto_of_tendsto (((ht D).const_mul _).div (ht ∅) h0.ne')
    (((tendsto_finsetSum _ fun S _ => (ht S).const_mul (∏ k ∈ S, c k)).div
      ((ht ∅).const_mul (a : ℝ)) (mul_pos ha' h0).ne').pow a) ?_
  filter_upwards [(ht ∅).eventually (lt_mem_nhds h0)] with k hk
  let w (k) := if k ∈ D then c k else 0
  have h1 := pack_optional hij (strength h k) hf (fun l => dyadicProjection k (x l)) (c := w)
    (fun l => by unfold w; split_ifs; exact hc _; exact le_rfl) D (fun l hl => ite_eq_right hl)
    ha (by rwa [Fintype.card_fin]) hD (u := Prod.fst) (v := torusTarget (dyadicProjection k)) hk
  have hw {S : Finset (Fin n)} (hS : S ⊆ D) : (∏ l ∈ S, w l) = ∏ l ∈ S, c l :=
    Finset.prod_congr rfl fun l hl => ite_eq_left (hS hl)
  rw [hw (Finset.Subset.refl _)] at h1
  refine h1.trans_eq ?_
  congr 2
  exact Finset.sum_congr rfl fun S hS => by rw [hw (Finset.mem_powersetCard.mp hS).1]; rfl

theorem word_optional (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (R : ℕ) (x : Fin n → Site) (ha : 1 ≤ a)
    (hn : Even n) (D : Finset (Fin n)) (hD : D.card = 2 * a)
    {c : Fin n → ℝ} (hc : ∀ k, 0 ≤ c k) (h0 : 0 < Circle.word i j ν R f x Finset.univ ∅) :
    (∏ l ∈ D, c l) * Circle.word i j ν R f x Finset.univ D ≤ Circle.word i j ν R f x Finset.univ ∅ *
      ((∑ S ∈ D.powersetCard 2, (∏ l ∈ S, c l) * Circle.word i j ν R f x Finset.univ S) /
        (a * Circle.word i j ν R f x Finset.univ ∅)) ^ a := by
  have hd : 0 < double i j ν R := (Growth.profile h hij).double_pos R
  have hu : 0 < √(axial i j ν R) / √2 :=
    div_pos (Real.sqrt_pos.mpr ((Growth.profile h hij).pos R)) (Real.sqrt_pos.mpr two_pos)
  set u := √(axial i j ν R) / √2 with hud
  set d := double i j ν R with hdd
  have he (S : Finset (Fin n)) : (∏ k ∈ S, c k * (u / d)) *
      (Circle.read ν (fun k => Circle.null i (f k)) x Finset.univ S).re =
        u ^ n * ((∏ l ∈ S, c l) * Circle.word i j ν R f x Finset.univ S) := by
    have h1 : (Finset.univ \ S).card + S.card = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin]
    have h2 : u ^ n = u ^ (Finset.univ \ S).card * u ^ S.card := by rw [← pow_add, h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Circle.word, ← hud, ← hdd, div_pow, h2]
    field_simp
  have h1 : (Circle.read ν (fun k => Circle.null i (f k)) x Finset.univ ∅).re =
      u ^ n * Circle.word i j ν R f x Finset.univ ∅ := by simpa using he ∅
  have h2 := read_optional h hij hf x (c := fun k => c k * (u / d))
    (fun k => mul_nonneg (hc k) (div_pos hu hd).le) D ha hn hD (by
    rw [h1]
    exact mul_pos (pow_pos hu n) h0)
  simp only [he] at h2
  rw [h1, ← Finset.mul_sum, mul_div_mul_left _ _ (pow_pos hu n).ne', mul_left_comm (a : ℝ),
    mul_div_mul_left _ _ (pow_pos hu n).ne', div_le_iff₀ h0,
    mul_comm _ (Circle.word i j ν R f x Finset.univ ∅)] at h2
  exact h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
