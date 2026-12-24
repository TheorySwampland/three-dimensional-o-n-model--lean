module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
import Mathlib.Algebra.BigOperators.Fin

/-! The family of the first `r` orthogonal planes. Its joint turn is the first
structure of the quaternion pair, and its ratio on a prism is a ratio of two
cycles of layers, continuity/smooth-charge.md, lines 125–139. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram Filter
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {r : ℕ}

/-- The plane of two consecutive coordinates. -/
def pairFamily (r : ℕ) (hN : 2 * r ≤ N.val) : Plane.Family N (Fin r) where
  first l := ⟨2 * l.val, by omega⟩
  second l := ⟨2 * l.val + 1, by omega⟩
  ne l h := by
    have := congrArg Fin.val h
    simp at this
  separate l m h := by
    have hv : l.val ≠ m.val := fun he => h (Fin.ext he)
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩
    all_goals
      have := congrArg Fin.val he
      simp only at this
      omega

/-- A sum over the paired coordinates. -/
theorem sum_pairs (hN : 2 * r ≤ N.val) {g : Fin N → ℝ}
    (hg : ∀ c : Fin N, ¬c.val < 2 * r → g c = 0) :
    ∑ c, g c = ∑ l, (g ((pairFamily r hN).first l) + g ((pairFamily r hN).second l)) := by
  let e : Fin r × Fin 2 → Fin N := fun x => ⟨2 * x.1.val + x.2.val, by omega⟩
  have he : Function.Injective e := by
    intro x y h
    have hv := congrArg Fin.val h
    change 2 * x.1.val + x.2.val = 2 * y.1.val + y.2.val at hv
    have h1 : x.1.val = y.1.val := by omega
    have h2 : x.2.val = y.2.val := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have h0 : ∀ c ∉ Set.range e, g c = 0 := by
    intro c hc
    refine hg c fun hlt => hc ⟨(⟨c.val / 2, by omega⟩, ⟨c.val % 2, by omega⟩), Fin.ext ?_⟩
    change 2 * (c.val / 2) + c.val % 2 = c.val
    omega
  rw [← Fintype.sum_of_injective e he (fun x => g (e x)) g h0 fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_two]
  rfl

theorem pairs_first (hN : 2 * r ≤ N.val) (l : Fin r) (x : SpinSpace N) :
    (pairs r hN).turn.op x ((pairFamily r hN).first l) = -x ((pairFamily r hN).second l) := by
  have hl : ((pairFamily r hN).first l).val < 2 * r := by change 2 * l.val < 2 * r; omega
  have hs : (pairs r hN).sign ((pairFamily r hN).first l) = -1 := by
    change (if 2 * l.val < 2 * r then if (2 * l.val) % 2 = 0 then (-1:ℝ) else 1 else 0) = -1
    rw [ite_eq_left (show 2 * l.val < 2 * r by omega), ite_eq_left (by omega)]
  have hw : (pairs r hN).swap ((pairFamily r hN).first l) = (pairFamily r hN).second l := by
    ext
    rw [pairs_val hN hl]
    change (if (2 * l.val) % 2 = 0 then 2 * l.val + 1 else 2 * l.val - 1) = 2 * l.val + 1
    rw [ite_eq_left (by omega)]
  rw [Pairing.turn_op, hs, hw, neg_one_mul]

theorem pairs_second (hN : 2 * r ≤ N.val) (l : Fin r) (x : SpinSpace N) :
    (pairs r hN).turn.op x ((pairFamily r hN).second l) = x ((pairFamily r hN).first l) := by
  have hl : ((pairFamily r hN).second l).val < 2 * r := by change 2 * l.val + 1 < 2 * r; omega
  have hs : (pairs r hN).sign ((pairFamily r hN).second l) = 1 := by
    change (if 2 * l.val + 1 < 2 * r then if (2 * l.val + 1) % 2 = 0 then (-1:ℝ) else 1 else 0) = 1
    rw [ite_eq_left (show 2 * l.val + 1 < 2 * r by omega), ite_eq_right (by omega)]
  have hw : (pairs r hN).swap ((pairFamily r hN).second l) = (pairFamily r hN).first l := by
    ext
    rw [pairs_val hN hl]
    change (if (2 * l.val + 1) % 2 = 0 then 2 * l.val + 1 + 1 else 2 * l.val + 1 - 1) = 2 * l.val
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  rw [Pairing.turn_op, hs, hw, one_mul]

theorem pairs_outside (hN : 2 * r ≤ N.val) {c : Fin N} (hc : ¬c.val < 2 * r) (x : SpinSpace N) :
    (pairs r hN).turn.op x c = 0 := by
  have hs : (pairs r hN).sign c = 0 := ite_eq_right hc
  rw [Pairing.turn_op, hs, zero_mul]

theorem pairs_link (hN : 2 * r ≤ N.val) (t : ℂ) (s u : Spin N) :
    (pairs r hN).turn.link t s.val u.val - (⟪s.val, u.val⟫_ℝ : ℂ) =
      ∑ l, ((Complex.cosh t - 1) *
          (contact ((pairFamily r hN).first l) ((pairFamily r hN).second l) s u : ℂ) +
        Complex.I * Complex.sinh t *
          (wedge ((pairFamily r hN).first l) ((pairFamily r hN).second l) s u : ℂ)) := by
  have h1 : ⟪(pairs r hN).turn.op s.val, (pairs r hN).turn.op u.val⟫_ℝ =
      ∑ l, contact ((pairFamily r hN).first l) ((pairFamily r hN).second l) s u := by
    rw [Pairing.inner_eq_sum, sum_pairs hN fun c hc => by rw [pairs_outside hN hc, zero_mul]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pairs_first, pairs_first, pairs_second, pairs_second, contact]
    ring
  have h2 : ⟪s.val, (pairs r hN).turn.op u.val⟫_ℝ =
      -∑ l, wedge ((pairFamily r hN).first l) ((pairFamily r hN).second l) s u := by
    rw [Pairing.inner_eq_sum, sum_pairs hN fun c hc => by rw [pairs_outside hN hc, mul_zero],
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pairs_first, pairs_second, wedge]
    ring
  rw [Turn.link, h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

/-- The joint ratio of all planes is the ratio of two cycles of layers. -/
theorem pairRatio_prism (hN : 2 * r ≤ N.val) (hβ : 0 ≤ β) (M m : ℕ) [NeZero M]
    (h : ZMod M × ZMod M → ℝ) :
    Real.log (Plane.familyRatio (pairFamily r hN) Prod.fst (target (prismMap (m+2) M)) (fun _ => β)
      (action β (prismMap (m+2) M)) fun _ => lateralTable h) =
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (pairs r hN).turn) h (sectionPotential N β M)) m) -
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (pairs r hN).turn) 0 (sectionPotential N β M)) m) := by
  have hQ (σ : ZMod (m+2) × ZMod M × ZMod M → Spin N) :
      ∑ l, twist Prod.fst (target (prismMap (m+2) M)) (fun _ => β) ((pairFamily r hN).first l)
        ((pairFamily r hN).second l) (lateralTable h) σ =
      ∑ k, β * ∑ x, ((pairs r hN).turn.link (h x : ℂ) (σ (k, x)).val (σ (k+1, x)).val -
        (⟪(σ (k, x)).val, (σ (k+1, x)).val⟫_ℝ : ℂ)) := by
    simp only [twist_time]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ => (pairs_link hN _ _ _).symm
  rw [Plane.familyRatio, integral_prism hβ (pairs r hN).turn M m h _ hQ, Complex.ofReal_re,
    partition_prism hβ (pairs r hN).turn M m]
  exact Real.log_div (cycle_pos hβ _ _ _ m).ne' (cycle_pos hβ _ _ _ m).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
