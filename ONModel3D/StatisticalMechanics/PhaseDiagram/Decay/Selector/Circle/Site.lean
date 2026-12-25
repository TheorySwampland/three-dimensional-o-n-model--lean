module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Upper
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Fact

/-! The explicit bound of the masses of the permutations at points in general position,
nullcone/diagram.md (3), (8), without auxiliary labels. The directions of the marks are free
unit vectors; the bound is a pairing sum in the matrix `edge` with at most two marks doubled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Set Function
open scoped Topology
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {f : Fin n → Fin N → ℝ} {p : Fin n → Space} {a : ℕ} {b : ℝ}

/-- The sum over the pairs of doubled marks. -/
def twice (W : Fin n → Fin n → ℝ) : ℝ := ∑ S ∈ Finset.univ.powersetCard 2, seatSum W Finset.univ S

/-- The bound for the double labels at `2 * a` points. -/
def psi (b : ℝ) (a : ℕ) (W : Fin n → Fin n → ℝ) : ℝ :=
  pairSum W Finset.univ * (b ^ 2 / 2 * twice W / (a * pairSum W Finset.univ)) ^ a

/-- The inequality of the optional labels in the units of the radius. -/
theorem word_ratio (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (R : ℕ) (x : Fin n → Site) (ha : 1 ≤ a)
    (hn : n = 2 * a) (h0 : 0 < word i j ν R f x Finset.univ ∅) :
    word i j ν R f x Finset.univ Finset.univ ≤ word i j ν R f x Finset.univ ∅ *
      ((∑ S ∈ Finset.univ.powersetCard 2, word i j ν R f x Finset.univ S) /
        (a * word i j ν R f x Finset.univ ∅)) ^ a := by
  have hd : 0 < double i j ν R := (Growth.profile h hij).double_pos R
  have hu : 0 < √(axial i j ν R) / √2 :=
    div_pos (Real.sqrt_pos.mpr ((Growth.profile h hij).pos R)) (Real.sqrt_pos.mpr two_pos)
  set u := √(axial i j ν R) / √2 with hud
  set d := double i j ν R with hdd
  have he (S : Finset (Fin n)) : (∏ _k ∈ S, u / d) *
      (read ν (fun k => null i (f k)) x Finset.univ S).re = u ^ n * word i j ν R f x Finset.univ S := by
    have h1 : (Finset.univ \ S).card + S.card = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin]
    have h2 : u ^ n = u ^ (Finset.univ \ S).card * u ^ S.card := by rw [← pow_add, h1]
    rw [Finset.prod_const, word, ← hud, ← hdd, div_pow, h2]
    field_simp
  have h1 : (read ν (fun k => null i (f k)) x Finset.univ ∅).re =
      u ^ n * word i j ν R f x Finset.univ ∅ := by simpa using he ∅
  have h2 := read_le h hij hf x (c := fun _ => u / d) (fun _ => div_pos hu hd) ha hn (by
    rw [h1]
    exact mul_pos (pow_pos hu n) h0)
  simp only [he] at h2
  rw [h1, ← Finset.mul_sum, mul_div_mul_left _ _ (pow_pos hu n).ne', mul_left_comm (a : ℝ),
    mul_div_mul_left _ _ (pow_pos hu n).ne', div_le_iff₀ h0, mul_comm] at h2
  exact h2

/-- The bound of the double labels at points in general position. -/
theorem word_psi (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hL : Low i j ν)
    (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν)
    (hb : ∀ᶠ R in atTop, Chain.coefficient i j ν R ≤ b)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 = 1) (hp : Apart p) (ha : 1 ≤ a)
    (hn : n = 2 * a) (h0 : 0 < pairSum (edge i f p) Finset.univ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, word i j ν R f (fun l => corner R (p l)) Finset.univ Finset.univ ≤
      psi b a (edge i f p) + η := by
  have hf' : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1 := fun l => (hf l).le
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set P := pairSum (edge i f p) Finset.univ with hPd
  let G (z y : ℝ) : ℝ := y * (z / (a * y)) ^ a
  have hG (z : ℝ) : ContinuousAt (fun y => G z y) P :=
    continuousAt_id.mul ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_pos ha' h0).ne').pow a)
  have hG' : Continuous fun z => G z P := continuous_const.mul ((continuous_id.div_const _).pow a)
  -- a small excess of the sum over the pairs
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ : ℝ, 0 < δ ∧
      G (b ^ 2 / 2 * twice (edge i f p) + δ) P < psi b a (edge i f p) + η := by
    have h1 : ContinuousAt (fun δ : ℝ => G (b ^ 2 / 2 * twice (edge i f p) + δ) P) 0 :=
      (hG'.comp (continuous_const.add continuous_id)).continuousAt
    have h2 : (fun δ : ℝ => G (b ^ 2 / 2 * twice (edge i f p) + δ) P) 0 <
        psi b a (edge i f p) + η := by
      simp only [add_zero, G]
      exact lt_add_of_pos_right _ hη
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds h2))
    exact ⟨ε / 2, by positivity, h3 (by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
      linarith)⟩
  have hw := tendsto_word hL hf' hp Finset.univ
  have hc : (0 : ℝ) < ((Finset.univ : Finset (Fin n)).powersetCard 2).card + 1 := by positivity
  have h1 : ∀ᶠ R : ℕ in atTop, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      word i j ν R f (fun l => corner R (p l)) Finset.univ S ≤
        share (Chain.coefficient i j ν R) S.card * seatSum (edge i f p) Finset.univ S +
          δ / (((Finset.univ : Finset (Fin n)).powersetCard 2).card + 1) :=
    (Finset.eventually_all _).mpr fun S hS => word_upper h hij hL hP hα hf' hp _ S
      (Finset.subset_univ S) (Finset.mem_powersetCard.mp hS).2.le (fun l _ => hf l) (by positivity)
  obtain ⟨a₀, _, ha₀, hab⟩ := hα
  filter_upwards [h1, hb, hab, hw.eventually (lt_mem_nhds h0),
    ((hG (b ^ 2 / 2 * twice (edge i f p) + δ)).tendsto.comp hw).eventually (gt_mem_nhds hδG)]
    with R h1 hb hab h2 h3
  refine (word_ratio h hij hf' R _ ha hn h2).trans (le_trans ?_ h3.le)
  have hα0 : 0 ≤ Chain.coefficient i j ν R := ha₀.le.trans hab.1
  have hS : ∑ S ∈ Finset.univ.powersetCard 2, word i j ν R f (fun l => corner R (p l))
      Finset.univ S ≤ b ^ 2 / 2 * twice (edge i f p) + δ := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, twice, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_
      (seatSum_nonneg (edge_nonneg hf') _ _)) ?_
    · rw [(Finset.mem_powersetCard.mp hS).2]
      change Chain.coefficient i j ν R ^ 2 / 2 ≤ b ^ 2 / 2
      gcongr
    · rw [mul_div_assoc', div_le_iff₀ hc]
      nlinarith
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun S _ =>
    word_nonneg h hij hf' ((Growth.profile h hij).double_pos R).le _ _ _)
      (mul_pos ha' h2).le) (div_le_div_of_nonneg_right hS (mul_pos ha' h2).le) a) h2.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
