module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange.Average
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Touch.Result
import Mathlib.Tactic.Ring

/-! Exterior records can retain both signs on the terminal wall. Turn
the wall components, then average their fields, paying only for the
crossing edges incident to such components. This gives a two-sided
unnormalized estimate for the contact step of response/animal.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange

open ExternalField (Profile action)
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open FixedCenter.Large.Sign (flip flip_hidden flip_other unit abs_unit)
open ShortArm.Flag (Bond axis)

open Orbit (turn)
open ShortArm.Cross (crossing)
open Cut (outer strip)

variable {N : ℕ+} {β : ℝ} {R r : ℕ} {F : Pattern N (box R) → ℝ}

theorem term_flip (β : ℝ) (a : Fin N) (hr : r < R) (w : Profile N) (D : Finset Bond)
    (hF : Cut.Inside (box r) F) (σ : Pattern N (box R)) (ε : ↥(box R) → ℤˣ) :
    let τ := flip a (turn (fixed R r D) D ε) σ
    let B := outer (box R) (box r)
    term β a w B D F τ =
      term β a (strip a w) B D F σ * tilt a w τ *
        Real.exp (crossing β a (box r) τ - crossing β a (box r) σ) := by
  have hU : box r ⊆ box R := fun _ hx => mem_box_iff.mpr ((mem_box_iff.mp hx).trans hr.le)
  have hw : ∀ x, strip a w x a = 0 := by simp [strip]
  have he := Flip.free β a hU hw (turn_inside (D := D) ε) (turn_conn ε) σ
  dsimp only
  rw [term,term,test_fixed a D ε σ hF,Flip.strip β a w,Real.exp_add,← mul_assoc,
    mul_assoc (F σ),he]
  unfold tilt
  ring

theorem result (hβ : 0 ≤ β) (a : Fin N) : Cut.Exchange β a := by
  intro R r hr w hw D hD
  have hψ := isFactor hr hw D
  refine ⟨factor a w D,hψ,?_⟩
  intro F hF hi hp
  let B := outer (box R) (box r)
  refine compare_integral a (fixed R r D) D (continuous_term β a w B D hF)
    (continuous_term β a (strip a w) B D (F := fun σ => factor a w D σ * F σ)
      (hψ.cont.mul hF))
    (c := Real.exp (12 * β * Cut.contacts R r D)) ?_
  intro σ
  rw [← term_average (B := B) hr hw hD β F σ]
  refine compare_average fun ε => ?_
  exact exp_comparison (term_flip β a hr w D hi σ ε)
    (mul_nonneg (term_nonneg hβ a (strip a w) B D hp σ) (Real.exp_pos _).le)
    (Touch.cost hβ a (turn_inside ε) (turn_miss ε) σ)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange
end
