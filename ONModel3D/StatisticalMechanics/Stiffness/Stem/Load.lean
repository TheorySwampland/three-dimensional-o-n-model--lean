module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Statement
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! At several places with disjoint surroundings, weighted sums of the costs of the
amplitudes are all large with a probability close to the product of the
single-site prices. The weights are at most one, and their sums are small
against the scale, continuity/span.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open MeasureTheory
open Color (amplitude)
open Mark (Axes)
open scoped Classical ENNReal

variable {N : ℕ+} {β : ℝ}

theorem exists_load (N : ℕ+) (hβ : 0 ≤ β) : ∃ a : ℝ, 0 < a ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)), IsGibbsState β ν → ∀ (E : Axes N) (l : ℕ)
      (s : ℝ), 0 < s → ∀ (d : Fin l → Site → ℝ) (U : Fin l → Finset Site),
        (∀ i j, i ≠ j → Disjoint (U i) (U j)) → (∀ i y, d i y ∈ Set.Icc (0:ℝ) 1) →
          (∀ i, ∑ y ∈ U i, d i y ≤ a * s) →
            ν.toMeasure.real {σ | ∀ i, 77 / 20 ≤ ∑ y ∈ U i, d i y * expense E s σ y} ≤
              Real.exp (-(191 / 100 * l * s)) := by
  obtain ⟨C, hC, h⟩ := exists_exponential N hβ (θ := 199 / 200) (by norm_num) (by norm_num)
  refine ⟨1 / (400 * (C + 1)), by positivity, fun ν hν E l s hs d U hU hd hsum => ?_⟩
  let A (x : Site) : ℝ := 199 / 200 * ∑ i, if x ∈ U i then d i x else 0
  have hA (i : Fin l) (x : Site) (hx : x ∈ U i) : A x = 199 / 200 * d i x := by
    simp only [A]
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right
      (Finset.disjoint_left.mp (hU i j hj.symm) hx)) fun h => (h (Finset.mem_univ i)).elim,
      ite_eq_left hx]
  let S := Finset.univ.biUnion U
  have hS (x : Site) (hx : x ∈ S) : A x ∈ Set.Icc (0:ℝ) (199 / 200) := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
    rw [hA i x hi]
    have := hd i x
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hb (g : Site → ℝ) : ∑ x ∈ S, A x * g x = 199 / 200 * ∑ i, ∑ x ∈ U i, d i x * g x := by
    rw [Finset.sum_biUnion fun i _ j _ hij => hU i j hij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [hA i x hx, mul_assoc]
  have h1 := h ν hν E S A A hS hS
  have hm : Measurable fun σ : SpinConfiguration N => ∑ x ∈ S, (A x * toll (amplitude E.p σ) x +
      A x * toll (amplitude E.q σ) x) := Finset.measurable_sum _ fun x _ =>
    ((measurable_toll E.p x).const_mul _).add ((measurable_toll E.q x).const_mul _)
  have h2 := real_le_of_exp hm.aemeasurable h1 (199 / 200 * (77 / 40 * l * s))
  have hsub : {σ : SpinConfiguration N | ∀ i, 77 / 20 ≤ ∑ y ∈ U i, d i y * expense E s σ y} ⊆
      {σ | 199 / 200 * (77 / 40 * l * s) ≤ ∑ x ∈ S, (A x * toll (amplitude E.p σ) x +
        A x * toll (amplitude E.q σ) x)} := by
    intro σ hσ
    have h3 (i : Fin l) : 77 / 40 * s ≤ ∑ y ∈ U i,
        d i y * (toll (amplitude E.p σ) y + toll (amplitude E.q σ) y) := by
      have h4 : ∑ y ∈ U i, d i y * expense E s σ y = 2 / s * ∑ y ∈ U i,
          d i y * (toll (amplitude E.p σ) y + toll (amplitude E.q σ) y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [expense]; ring
      have h5 := hσ i
      rw [h4, div_mul_eq_mul_div, le_div_iff₀ hs] at h5
      linarith only [h5]
    have h6 := Finset.card_nsmul_le_sum Finset.univ _ _ fun i _ => h3 i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    simp only [Set.mem_ofPred_eq, ← mul_add, hb]
    linarith only [h6]
  refine (measureReal_mono hsub).trans (h2.trans (Real.exp_le_exp.mpr ?_))
  have h7 : ∑ x ∈ S, (A x + A x) ≤ 2 * (l * (1 / (400 * (C + 1)) * s)) := by
    have h8 := hb fun _ => 1
    simp only [mul_one] at h8
    have h9 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hsum i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h9
    have h10 : 0 ≤ ∑ i, ∑ x ∈ U i, d i x :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => (hd i x).1
    rw [Finset.sum_add_distrib, h8]
    linarith only [h9, h10]
  have h8 := mul_le_mul_of_nonneg_left h7 hC
  have h9 : C * (2 * (l * (1 / (400 * (C + 1)) * s))) ≤ 1 / 200 * (l * s) := by
    have h10 : C * (2 * (l * (1 / (400 * (C + 1)) * s))) = C / (C + 1) * (1 / 200 * (l * s)) := by
      field_simp
      ring
    rw [h10]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr
      (by linarith only))
  have h10 : (0:ℝ) ≤ l * s := by positivity
  linarith only [h8, h9, h10]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
