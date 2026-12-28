module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Interior

/-! Average the signed removal error before taking absolute values.
Windows of the exterior vector may be repeated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter NonGaussian
open Collision.Replica.Free (Dose)
open Collision.Ring (Stack)
open Collision.Odd (Target Near price averageSingleAt averageTripleAt foldedAt singleAt tripleAt
  mixedAt surplusAt scale_mixed folded_swap_at folded_perm_at Exterior exterior exterior_div
  exterior_mul exterior_sub exterior_add)

variable {μ : State} {z : UnitFn} {Γ : Ring.Gauge} {C M T η H ε B u : ℝ} {S : Stack}
  {n d : ℕ} {P N : List Dose} {p q v : Site}

/-- The signed removal error is averaged first. The surviving leg
then enters through the absolute value of its average. -/
private theorem mixed_exterior (hν : Active μ)
    (ht : Exterior n H B d P N) (hu : 0 < u)
    (hp : |Ring.link μ z n p v| ≤ 256 * Γ.rate u)
    (h : ∀ X Y, Target n H B d X Y →
      |foldedAt S μ z n Γ B X Y [(false,q),(true,p)] [(true,v)] -
        foldedAt S μ z n Γ B X Y [(false,q)] [] * Cloud.site μ z n [p] [v]| ≤
          price d T * Γ.rate ε) :
    exterior P N (fun X Y => mixedAt S μ z n Γ B X Y u p q v) ≤
      256 * |averageSingleAt S μ z n Γ B P N q| + price d T * (Γ.rate ε / Γ.rate u) := by
  simp only [mixedAt, exterior_div]
  refine scale_mixed (Γ.pos hu) hp ?_
  rw [averageSingleAt, ← exterior_mul, ← exterior_sub]
  refine ht.bound fun X Y hXY => ?_
  have hs : foldedAt S μ z n Γ B X Y [(false,q)] [] = singleAt S μ z n Γ B X Y q :=
    folded_swap_at S μ z n Γ B X Y [(true,q)] []
  rw [folded_perm_at S μ z n Γ B X Y (List.Perm.swap (false,q) (true,p) [])
    (List.Perm.refl [(true,v)])]
  simpa only [hs, site_pair hν] using h X Y hXY

variable {ν : Path}

theorem ReadyAt.pair (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B)
    (hu : 0 < u) (hε : 16 * u ≤ ε) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {p q v : Site},
      Target n H B d P N → Near n u p q v →
      |tripleAt S (ν n) z n Γ B P N u p q v| ≤
        256 * (|singleAt S (ν n) z n Γ B P N p| + |singleAt S (ν n) z n Γ B P N q|) +
        3 * price d T * (Γ.rate ε / Γ.rate u) := by
  filter_upwards [h.neutral d hB hu, h.excess d hB hu, link_bound_at h.control hu]
    with n hn he hl P N p q v ht ha
  have hm {x y : Site} (hx : Near n u x y v) :
      mixedAt S (ν n) z n Γ B P N u x y v ≤ 256 * |singleAt S (ν n) z n Γ B P N y| +
        price d T * (Γ.rate ε / Γ.rate u) := by
    refine mixed_upper_at (h.control.free n) hu (hl x v hx.first hx.between) ?_
    simpa [Replica.Gate.pack] using hn ht (hx.mixed_fit hε) (hx.mixed_reverse hε)
      (by simp) (by simp) rfl
  have hb : Near n u q p v := ⟨hu, ha.second, ha.first, ha.lower, ha.upper⟩
  refine pair_of_mixed_at (h.control.free n) (h.pos.trans_le hB) hu (hm ha) (hm hb) ?_
  simpa [Replica.Gate.pack] using he ht (ha.surplus_fit hε) (by simp) (by simp) (by simp)

theorem ReadyAt.pair_average (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B)
    (hu : 0 < u) (hε : 16 * u ≤ ε) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Dose} {p q v : Site},
      Exterior n H B d P N → Near n u p q v →
      |averageTripleAt S (ν n) z n Γ B P N u p q v| ≤
        256 * (|averageSingleAt S (ν n) z n Γ B P N p| + |averageSingleAt S (ν n) z n Γ B P N q|) +
        3 * price d T * (Γ.rate ε / Γ.rate u) := by
  filter_upwards [h.neutral d hB hu, h.excess d hB hu, link_bound_at h.control hu]
    with n hn he hl P N p q v ht ha
  have hm {x y : Site} (hx : Near n u x y v) :
      exterior P N (fun X Y => mixedAt S (ν n) z n Γ B X Y u x y v) ≤
        256 * |averageSingleAt S (ν n) z n Γ B P N y| + price d T * (Γ.rate ε / Γ.rate u) := by
    refine mixed_exterior (h.control.free n) ht hu (hl x v hx.first hx.between) fun X Y hXY => ?_
    simpa [Replica.Gate.pack] using hn hXY (hx.mixed_fit hε) (hx.mixed_reverse hε)
      (by simp) (by simp) rfl
  have hb : Near n u q p v := ⟨hu, ha.second, ha.first, ha.lower, ha.upper⟩
  have hs : |exterior P N (fun X Y => surplusAt S (ν n) z n Γ B X Y u p q v)| ≤
      price d T * (Γ.rate ε / Γ.rate u) := by
    simp only [surplusAt, exterior_div]
    rw [abs_div, abs_of_pos (Γ.pos hu), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (ht.bound fun X Y hXY => ?_) (Γ.pos hu).le
    simpa [Replica.Gate.pack] using he hXY (ha.surplus_fit hε) (by simp) (by simp) (by simp)
  have hh : |exterior P N (fun X Y =>
        tripleAt S (ν n) z n Γ B X Y u p q v + surplusAt S (ν n) z n Γ B X Y u p q v)| ≤
      exterior P N (fun X Y =>
        mixedAt S (ν n) z n Γ B X Y u p q v + mixedAt S (ν n) z n Γ B X Y u q p v) :=
    (ht.abs_le _).trans (ht.mono fun X Y _ =>
      positive_at S (h.control.free n) z n Γ (h.pos.trans_le hB) X Y hu p q v)
  rw [exterior_add, exterior_add] at hh
  rw [← add_sub_cancel_right (averageTripleAt S (ν n) z n Γ B P N u p q v)
    (exterior P N (fun X Y => surplusAt S (ν n) z n Γ B X Y u p q v)), averageTripleAt]
  refine (abs_sub _ _).trans ((add_le_add (hh.trans (add_le_add (hm ha) (hm hb))) hs).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
