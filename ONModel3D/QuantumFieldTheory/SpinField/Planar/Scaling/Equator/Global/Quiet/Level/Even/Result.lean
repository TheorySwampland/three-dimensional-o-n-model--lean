module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a fixed norm ball of the positive cone the covariance of the even readings has a quadratic upper bound in the ordinary covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical Filter MeasureTheory NonGaussian
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {c Δ B : ℝ}

private theorem choose_windows {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure} (hx : Positive hu X) (hb : ‖X‖ ≤ B) :
    ∃ f : ℕ → RealTest, (∀ n, Collision.Window (f n)) ∧
      (∀ n, ‖reading hu (f n)‖ ≤ B+1) ∧ Tendsto (fun n => reading hu (f n)) atTop (𝓝 X) := by
  obtain ⟨g,hg,ht⟩ := hx.compact
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ht.norm.eventually_le_const (by linarith : ‖X‖ < B+1))
  exact ⟨fun n => g (n+N),fun _ => hg _,fun n => hN _ (Nat.le_add_left N n),
    (tendsto_add_atTop_iff_nat N).mpr ht⟩

theorem cosh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : Lp ℝ 2 Q.toMeasure, Positive hu X → Positive hu Y →
      ‖X‖ ≤ B → ‖Y‖ ≤ B →
      (∫ w, Real.cosh (X w) * Real.cosh (Y w) ∂Q.toMeasure) -
        (∫ w, Real.cosh (X w) ∂Q.toMeasure) * (∫ w, Real.cosh (Y w) ∂Q.toMeasure) ≤
        C * (∫ w, X w * Y w ∂Q.toMeasure)^2 := by
  let R := Real.exp (4*(1+2*(B+1)^2))
  refine ⟨4*R^2,by unfold R; positivity,fun X Y hx hy hX hY => ?_⟩
  obtain ⟨f,hf,bf,hf'⟩ := choose_windows hx hX
  obtain ⟨g,hg,bg,hg'⟩ := choose_windows hy hY
  have hp' : 0 < B+1 := by positivity
  have h₁ := covariance_limit hp'
    (fun n => tame_reading hu hr hp' (hf n) (bf n))
    (fun n => tame_reading hu hr hp' (hg n) (bg n)) hf' hg'
  have h₂ := (((hf'.inner (𝕜 := ℝ) hg').const_mul 2).pow 2).const_mul (R^2)
  have he : covariance X Y ≤ R^2 * (2 * ⟪X,Y⟫_ℝ)^2 :=
    le_of_tendsto_of_tendsto h₁ h₂ (.of_forall fun n =>
      window hν hS hp hQ hu hr hp' (hf n) (hg n) (bf n) (bg n))
  rw [← inner_eq X Y]
  exact he.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
