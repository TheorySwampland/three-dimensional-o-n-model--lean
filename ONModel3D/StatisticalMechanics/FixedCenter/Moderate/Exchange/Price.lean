module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableStable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The best safe replacement of a table of squared radii. Its value controls the
increase of every larger table, up to a price for the sites where the radius drops
by a large factor, research/critical-state/work/moderate.md, section 7.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {u v : E → I} {J : E → ℝ}

/-- The largest increase after a replacement of the squared radii by `r` on a set of sites,
with a price `A` for each unit of squared radius and `Λ` for each replaced site. -/
def price (u v : E → I) (J : E → ℝ) (q A Λ r : ℝ) (s : E → ℝ) (x : I → ℝ) : ℝ :=
  Finset.univ.sup' ⟨∅,Finset.mem_univ _⟩ fun S : Finset I =>
    q * tableGain u v J (fun e => q * s e) (S.piecewise (fun _ => r) x) - A * ∑ i, x i -
      Λ * S.card

omit [Fintype I] in
theorem continuous_piecewise (S : Finset I) (r : ℝ) :
    Continuous fun x : I → ℝ => S.piecewise (fun _ => r) x := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ S
  · simpa only [Finset.piecewise_eq_of_mem _ _ _ h] using continuous_const
  · simpa only [Finset.piecewise_eq_of_notMem _ _ _ h] using continuous_apply i

theorem continuous_price (hJ : ∀ e, 0 ≤ J e) (q A Λ r : ℝ) (s : E → ℝ) :
    Continuous (price u v J q A Λ r s) := by
  refine Continuous.finset_sup'_apply _ fun S _ => ?_
  exact ((continuous_const.mul ((continuous_tableGain hJ _).comp (continuous_piecewise S r))).sub
    (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i))).sub
      continuous_const

omit [Fintype I] in
theorem piecewise_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (S : Finset I) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : I) :
    0 ≤ S.piecewise (fun _ => r) x i ∧ S.piecewise (fun _ => r) x i ≤ 1 := by
  by_cases h : i ∈ S
  · rw [Finset.piecewise_eq_of_mem _ _ _ h]
    exact ⟨h0,h1⟩
  · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
    exact hx i

theorem le_price (hJ : ∀ e, 0 ≤ J e) {q c C K r Λ : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hc0 : 0 ≤ c) (hcr : c ≤ r) (hcK : c * K ≤ 1)
    (hst : ∀ y w : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (∀ i, c * y i ≤ w i) → ∀ t : E → ℝ, q * tableGain u v J t y ≤
        tableGain u v J (fun e => q * t e) w + C * ∑ i, |w i - y i|)
    (j : ℕ) (s : E → ℝ) {x y : I → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    q * q * 4 ^ j * tableGain u v J s y - q * C * ∑ i, y i ≤
      price u v J q (q * C) Λ r (fun e => 2 ^ j * s e) x +
        (q * C + Λ) * (Finset.univ.filter fun i => K * x i < y i).card := by
  let S : Finset I := Finset.univ.filter fun i => K * x i < y i
  let w := S.piecewise (fun _ => r) x
  have hxb (i : I) : 0 ≤ x i ∧ x i ≤ 1 := ⟨hx i,(hxy i).trans (hy i)⟩
  have hyb (i : I) : 0 ≤ y i ∧ y i ≤ 1 := ⟨(hx i).trans (hxy i),hy i⟩
  have hc1 : c ≤ 1 := hcr.trans h1
  have hw (i : I) : c * y i ≤ w i := by
    by_cases h : i ∈ S
    · simp only [w, Finset.piecewise_eq_of_mem _ _ _ h]
      exact (mul_le_of_le_one_right hc0 (hyb i).2).trans hcr
    · simp only [w, Finset.piecewise_eq_of_notMem _ _ _ h]
      have h2 : y i ≤ K * x i := not_lt.mp fun h3 => h (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i,h3⟩)
      calc
        _ ≤ c * (K * x i) := mul_le_mul_of_nonneg_left h2 hc0
        _ = (c * K) * x i := by ring
        _ ≤ x i := mul_le_of_le_one_left (hxb i).1 hcK
  have h2 := hst y w hyb (piecewise_mem h0 h1 S hxb) hw fun e => 2 ^ j * s e
  have h3 : ∑ i, |w i - y i| ≤ S.card + (∑ i, y i - ∑ i, x i) := by
    have h4 : (S.card : ℝ) = ∑ i, if i ∈ S then (1:ℝ) else 0 := by simp
    rw [h4, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 := sub_nonneg.mpr (hxy i)
    by_cases h : i ∈ S
    · have h6 := piecewise_mem h0 h1 S hxb i
      simp only [h, ite_true]
      have h7 : |w i - y i| ≤ 1 := abs_le.mpr
        ⟨by linarith only [h6.1, (hyb i).2],by linarith only [h6.2, (hyb i).1]⟩
      linarith only [h7, h5]
    · simp only [w, Finset.piecewise_eq_of_notMem _ _ _ h, h, ite_false, zero_add]
      rw [abs_sub_comm, abs_of_nonneg h5]
  have h4 := tableGain_pow (u := u) (v := v) hJ s y j
  have h5 := Finset.le_sup' (fun S : Finset I =>
    q * tableGain u v J (fun e => q * (2 ^ j * s e)) (S.piecewise (fun _ => r) x) -
      q * C * ∑ i, x i - Λ * S.card) (Finset.mem_univ S)
  have h6 := mul_le_mul_of_nonneg_left h2 hq
  have h7 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hq hC)
  have h8 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hq hq)
  change _ ≤ price u v J q (q * C) Λ r (fun e => 2 ^ j * s e) x + (q * C + Λ) * S.card
  change q * tableGain u v J (fun e => q * (2 ^ j * s e)) w - q * C * ∑ i, x i - Λ * S.card ≤
    price u v J q (q * C) Λ r (fun e => 2 ^ j * s e) x at h5
  linarith only [h5, h6, h7, h8]

/-- The price is attained at some set of sites. -/
theorem exists_price (q A Λ r : ℝ) (s : E → ℝ) (x : I → ℝ) : ∃ S : Finset I,
    price u v J q A Λ r s x = q * tableGain u v J (fun e => q * s e)
      (S.piecewise (fun _ => r) x) - A * ∑ i, x i - Λ * S.card := by
  obtain ⟨S,_,h⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset I)))
    ⟨∅,Finset.mem_univ _⟩ fun S : Finset I =>
      q * tableGain u v J (fun e => q * s e) (S.piecewise (fun _ => r) x) - A * ∑ i, x i -
        Λ * S.card
  exact ⟨S,h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
