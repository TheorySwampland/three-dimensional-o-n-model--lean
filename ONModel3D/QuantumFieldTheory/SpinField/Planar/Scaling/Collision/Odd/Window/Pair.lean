module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Pair.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Passage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Link
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound.Basic

/-! Independent exterior probability windows may be repeated. The
single-leg estimate keeps cancellation between all exterior choices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian Replica
open Free (Dose)
open Collision.Ring (Stack factor)

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ C M T η H ε B u : ℝ} {S : Stack}
  {n d : ℕ} {P N : List Dose} {p q v : Site}

/-- The signed removal error is averaged first. The surviving leg
then enters through the absolute value of its average. -/
private theorem mixed_exterior (hν : IsFreeBoundaryState betaChi ν)
    (ht : Exterior n H B d P N) (hu : 0 < u)
    (hp : |Ring.link ν z n p v| ≤ 256 * Γ.rate u)
    (h : ∀ X Y, Target n H B d X Y →
      |foldedAt S ν z n Γ B X Y [(false,q),(true,p)] [(true,v)] -
        foldedAt S ν z n Γ B X Y [(false,q)] [] * Cloud.site ν z n [p] [v]| ≤
          price d T * Γ.rate ε) :
    exterior P N (fun X Y => mixedAt S ν z n Γ B X Y u p q v) ≤
      256 * |averageSingleAt S ν z n Γ B P N q| + price d T * (Γ.rate ε / Γ.rate u) := by
  simp only [mixedAt, exterior_div]
  refine scale_mixed (Γ.pos hu) hp ?_
  rw [averageSingleAt, ← exterior_mul, ← exterior_sub]
  refine ht.bound fun X Y hXY => ?_
  have hs : foldedAt S ν z n Γ B X Y [(false,q)] [] = singleAt S ν z n Γ B X Y q :=
    folded_swap_at S ν z n Γ B X Y [(true,q)] []
  rw [folded_perm_at S ν z n Γ B X Y (List.Perm.swap (false,q) (true,p) [])
    (List.Perm.refl [(true,v)])]
  simpa only [hs, Cloud.site_pair hν] using h X Y hXY

theorem ReadyAt.pair_average (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B)
    (hu : 0 < u) (hε : 16 * u ≤ ε) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Dose} {p q v : Site},
      Exterior n H B d P N → Near n u p q v →
      |averageTripleAt S ν z n Γ B P N u p q v| ≤
        256 * (|averageSingleAt S ν z n Γ B P N p| + |averageSingleAt S ν z n Γ B P N q|) +
        3 * price d T * (Γ.rate ε / Γ.rate u) := by
  filter_upwards [h.neutral d hB hu, h.excess d hB hu, link_bound_at h.control hu]
    with n hn he hl P N p q v ht ha
  have hm {x y : Site} (hx : Near n u x y v) :
      exterior P N (fun X Y => mixedAt S ν z n Γ B X Y u x y v) ≤
        256 * |averageSingleAt S ν z n Γ B P N y| + price d T * (Γ.rate ε / Γ.rate u) := by
    refine mixed_exterior h.control.free ht hu (hl x v hx.first hx.between) fun X Y hXY => ?_
    simpa [Gate.pack] using hn hXY (hx.mixed_fit hε) (hx.mixed_reverse hε)
      (by simp) (by simp) rfl
  have hb : Near n u q p v := ⟨hu, ha.second, ha.first, ha.lower, ha.upper⟩
  have hs : |exterior P N (fun X Y => surplusAt S ν z n Γ B X Y u p q v)| ≤
      price d T * (Γ.rate ε / Γ.rate u) := by
    simp only [surplusAt, exterior_div]
    rw [abs_div, abs_of_pos (Γ.pos hu), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (ht.bound fun X Y hXY => ?_) (Γ.pos hu).le
    simpa [Gate.pack] using he hXY (ha.surplus_fit hε) (by simp) (by simp) (by simp)
  have hh : |exterior P N (fun X Y =>
        tripleAt S ν z n Γ B X Y u p q v + surplusAt S ν z n Γ B X Y u p q v)| ≤
      exterior P N (fun X Y =>
        mixedAt S ν z n Γ B X Y u p q v + mixedAt S ν z n Γ B X Y u q p v) :=
    (ht.abs_le _).trans (ht.mono fun X Y _ =>
      positive_at S h.control.free z n Γ (h.pos.trans_le hB) X Y hu p q v)
  rw [exterior_add, exterior_add] at hh
  rw [← add_sub_cancel_right (averageTripleAt S ν z n Γ B P N u p q v)
    (exterior P N (fun X Y => surplusAt S ν z n Γ B X Y u p q v)), averageTripleAt]
  refine (abs_sub _ _).trans ((add_le_add (hh.trans (add_le_add (hm ha) (hm hb))) hs).trans_eq ?_)
  ring

theorem Ready.pair_average (h : Ready ν z Δ C M T η H ε S) (d : ℕ) (hB : H ≤ B)
    (hu : 0 < u) (hε : 16 * u ≤ ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Dose} {p q v : Site},
      Exterior n H B d P N → Near n u p q v →
      |averageTriple S ν z n Δ B P N u p q v| ≤
        256 * (|averageSingle S ν z n Δ B P N p| + |averageSingle S ν z n Δ B P N q|) +
        3 * price d T * (factor Δ ε / factor Δ u) :=
  h.general.pair_average d hB hu hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
