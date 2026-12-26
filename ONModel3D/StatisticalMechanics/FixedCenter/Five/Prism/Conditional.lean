module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism.Comparison

/-! Integrate a comparison that holds at each fixed vector of exterior radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (prismMap action side target uniform torusGain)
open Moderate (planar)
open Moderate.Coupling (Distinct)
open Outer (Table weak strong fourth)
open Five.Path (gap radial)

variable {N : ℕ+} {a b c d : Fin N} {β t q : ℝ}


open Exchange (Cost high)
open Closure (p slack power scale)
open Split (Box avg)
open Moderate.Exchange (tableGain continuous_tableGain continuous_price)
variable {D : ℝ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable {A : Cost N D} {P : Table N V E} {l : ℕ} {B : ℝ}

/-- A conditional comparison, with one error depending only on the exterior radii. -/
def Conditional (A : Cost N D) (P : Table N V E) (t : ℝ) (l : ℕ) (B : ℝ) : Prop :=
  ∃ Y : (V → ℝ) → ℝ, Integrable (fun η => Y (P.total η)) P.γ ∧
    (∫ η, Y (P.total η) ∂P.γ) ≤ B*t^power*Fintype.card V ∧
    ∀ d, Box d → avg d (P.positive d) (high P.u P.v P.J P.s l) ≤
      avg d (P.negative d) (A.replacement P.u P.v P.J P.s l t) +
        (slack * P.angular (raised P.s l) d + Y d)

theorem Conditional.pair (h : Conditional A P t l B) (hn : Network P.u P.v P.J D)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : ∀ e, |P.s e| ≤ t) :
    A.Pair P.u P.v P.J P.s l t
      (slack * Large.gain P.u P.v P.J P.a P.b P.H (raised P.s l) +
        (B+slack*D)*t^power*Fintype.card V) P.a P.b P.c P.d := by
  obtain ⟨Y,hY,hB,hc⟩ := h
  let s := raised P.s l
  have hi := (P.int_of_cont (P.angular_cont s)).const_mul slack
  refine P.of_conditional (Y := fun d => slack * P.angular s d + Y d)
    (U := high P.u P.v P.J P.s l) (W := A.replacement P.u P.v P.J P.s l t)
    (continuous_const.mul (continuous_tableGain P.ferro _))
    (continuous_price P.ferro _ _ _ _ _) (hi.add hY) ?_ hc
  rw [integral_add hi hY,integral_const_mul]
  have he : Large.gain P.u P.v P.J P.a P.b P.H s =
      Real.log (mean P.H (Large.Plane.localRatio P.a P.b P.u P.v P.J 0 s)) :=
    Moderate.Exchange.gain_eq P.axes.ab P.ferro s
  have h₁ := P.angular_le hn ht' hs s
  rw [← he] at h₁
  have h₂ : t^2 ≤ t^power := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num [power])
  have hsl : 0 ≤ slack := by norm_num [slack]
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hsl hn.nonneg))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  change _ ≤ slack * Large.gain P.u P.v P.J P.a P.b P.H s + _
  linarith only [hB,h₃,mul_le_mul_of_nonneg_left h₁ hsl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism
end
