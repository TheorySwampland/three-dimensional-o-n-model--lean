module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Truncate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Boundary
public import Mathlib.Order.Filter.AtTopBot.Prod

/-! Local convergence in prisms as the width and period tend independently to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

open PhaseDiagram
open FixedCenter.Large (prismMap)
variable {ν : ProbabilityMeasure (SpinConfiguration N)}

abbrev prism (p : ℕ+ × ℕ+) := prismMap p.2.val p.1.val

theorem prism_injective (S : Finset Site) :
    ∀ᶠ p in atTop, Set.InjOn (prism p) (S : Set Site) := by
  have hval : Tendsto (fun n : ℕ+ => (n.val : ℤ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (f := PNat.val) ?_
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (⟨b+1,by omega⟩ : ℕ+)] with n hn
    exact (Nat.le_succ b).trans hn
  have hev (x y : Site) (i : Fin 3) : ∀ᶠ p : ℕ+ × ℕ+ in atTop,
      |x i-y i| < p.2.val ∧ |x i-y i| < p.1.val := by
    rw [← prod_atTop_atTop_eq]
    exact ((hval.comp tendsto_snd).eventually_gt_atTop _).and
      ((hval.comp tendsto_fst).eventually_gt_atTop _)

  have hall : ∀ᶠ p : ℕ+ × ℕ+ in atTop, ∀ x ∈ S, ∀ y ∈ S, ∀ i,
      |x i-y i| < p.2.val ∧ |x i-y i| < p.1.val :=
    (Finset.eventually_all S).mpr fun x _ => (Finset.eventually_all S).mpr fun y _ =>
      eventually_all.mpr (hev x y)
  filter_upwards [hall] with p hp x hx y hy h
  have he {a b : ℤ} {n : ℕ} (hc : (a : ZMod n) = b) (hl : |a-b| < n) : a = b := by
    have hd : (n : ℤ) ∣ a-b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hc,sub_self]
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hl)
  funext i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact he (congrArg Prod.fst h) (hp x hx y hy 0).1
  · exact he (congrArg (fun u => u.2.1) h) (hp x hx y hy 1).2
  · exact he (congrArg (fun u => u.2.2) h) (hp x hx y hy 2).2

theorem prism_limit (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsErgodicGibbsState β ν)
    (x : Site) :
    Tendsto (fun p : ℕ+ × ℕ+ => spinTwoPoint (torusState N β (prism p)) x)
      atTop (𝓝 (spinTwoPoint ν x)) := by
  rw [Threshold.equal_kernel hN hβ hν.2.1 hν.1]
  exact ((continuous_spinTwoPoint N x).tendsto _).comp
    (tendsto_periodic_of_two_le hN hβ (p := prism) tendsto_const_nhds prism_injective)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
