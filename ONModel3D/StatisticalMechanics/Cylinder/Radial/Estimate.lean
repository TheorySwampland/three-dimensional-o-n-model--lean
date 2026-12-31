module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Flux
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Prepared
import Mathlib.Tactic

/-! A single moment bound suffices for the radial variance inequality.
The residual and the visible gradient come from the same conditional
expectation of the extensive squared magnetization. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder

open MeasureTheory
open Sign (period Space)

variable {N L : ℕ+} {r : ℕ} [NeZero r] {β h H K J S : ℝ}

theorem Blocks.Input.mono {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {p : Site →+ T} {c : Fin N} {f C : (T → Spin N) → T → ℝ}
    {D : (T → Spin N) → T → T → ℝ}
    (hI : Blocks.Input β p h c f C D K) (hs : K ≤ S) : Blocks.Input β p h c f C D S :=
  { hI with
    fourth_C := fun i => (hI.fourth_C i).trans hs
    fourth_cov := fun i => (hI.fourth_cov i).trans hs
    fourth_f := fun i => (hI.fourth_f i).trans hs
    fourth_D := fun i => (hI.fourth_D i).trans hs }

namespace Radial

theorem estimate (hN : 2 ≤ N.val) (hβ : 0 < β) (hL : Even L.val)
    (hH : 1 ≤ H) (hK : 0 < K) (hJ : 0 < J) :
    let p := period r L
    let h := H / Fintype.card (Space r L)
    let μ := Ghost.law N β p h
    Resistance μ β h p (Sign.field β p h) (Sign.conduct β p h) K →
    Conditional.Tail μ (Sign.action β p h) J →
    ∀ f : Fin N → (Space r L → Spin N) → Space r L → ℝ,
    (∀ c, c ≠ 0 → ∃ C D, Cylinder.Blocks.Input β p h c (f c) C D S) →
    spread N β p H ≤ priceBound N r β K (max (8 * (49 * J)) S) / L.val^2 := by
  intro p h μ hr ht f hi
  have hs : 0 ≤ max (8 * (49 * J)) S := le_trans (by positivity) (le_max_left ..)
  refine prepared hN hβ hL hH hK hs hr (Conditional.F β p h) f
    (Conditional.continuous_F N β p h) (Conditional.blind_F N β p h)
    (flux hi) ?_ ?_
  · exact (Conditional.variance_est hβ.le ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  intro c hc
  obtain ⟨C,D,hI⟩ := hi c hc
  exact ⟨C,D,hI.mono (le_max_right ..)⟩

end Radial
end QFTModel.ONModel3D.StatisticalMechanics.Cylinder
