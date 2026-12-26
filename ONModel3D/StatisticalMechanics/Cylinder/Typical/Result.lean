module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Deviation
public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Typical
import Mathlib.Tactic

/-! Fixed-precision concentration at zero field for every positive integral aspect ratio, thermal/round.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter
open PhaseDiagram (torusMean spontaneousMagnetization_mem_Icc)

variable {N : ℕ+} {β ε : ℝ} {r : ℕ}

theorem exponential (hN : 2 ≤ N.val) (hβ : 0 < β) (hr : 0 < r) (hε : 0 < ε) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ᶠ L in Shape.widths, ∀ (n : ℕ) [NeZero n], n = r * L.val →
      (Periodic.law N L β n).real {σ | ε ≤ |‖torusMean σ‖ -
        spontaneousMagnetization N β|} ≤ A * Real.exp (-b * L.val) := by
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨δ,hδ,h⟩ := interval hN hβ hr (half_pos (sq_pos_of_pos hε))
  refine ⟨2, δ/2 * (ε^2/2), by norm_num, by positivity, ?_⟩
  filter_upwards [h] with L hL
  intro n _ hn
  subst n
  have ha : |δ/2| < δ := by rw [abs_of_pos (half_pos hδ)]; linarith
  have hp := hL (δ/2) ha
  have hm := hL (-(δ/2)) (by rwa [abs_neg])
  rw [neg_mul] at hm
  refine (deviation (by positivity) (spontaneousMagnetization_mem_Icc N β).1 hε hp hm).trans_eq ?_
  congr 2
  ring

theorem bulk (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hr : 0 < r) : Concentration.Bulk N β r := by
  obtain ⟨A,b,hA,hb,h⟩ := exponential hN hβ hr (half_pos hm)
  refine ⟨A,hA,b,hb,_,half_pos hm,?_⟩
  filter_upwards [h] with L hL
  intro n _ hn
  refine le_trans ?_ (hL n hn)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro σ hσ
  change ‖torusMean σ‖ < spontaneousMagnetization N β / 2 at hσ
  change spontaneousMagnetization N β / 2 ≤ |‖torusMean σ‖ - spontaneousMagnetization N β|
  exact le_abs.mpr (.inr (by linarith))

theorem shape (hN : 2 ≤ N.val) (hβ : 0 < β) :
    Shape.Typical N β (spontaneousMagnetization N β) := by
  apply Shape.Typical.of_exponential
  intro ε hε
  obtain ⟨A,b,-,hb,h⟩ := exponential hN hβ (by decide : 0 < 2) hε
  exact ⟨A,b,hb,h.mono fun L hL => hL (2 * L.val) rfl⟩

theorem tail (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hr : 0 < r) : Separation.Tail N β r :=
  Concentration.tail hβ hr (bulk hN hβ hm hr)


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
