module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Sample
import Mathlib.Tactic.Ring

/-! A local left observation is independent of the second report
when its dependencies avoid the shared data. A distant one sees
only those data and the unchanged part of the reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (conditional joint)
open scoped Classical

namespace Experiment

variable {Ω Y B A I : Type} [Fintype Ω] {n : ℕ}
    {P : Experiment Ω (Y × B) A I n} {Q : Law Ω} {f g : Ω → ℝ}
    {x z : Ω} {y v : Y}
variable {W : Type}

def Reads (P : Experiment Ω (Y × B) A I n) (r : Y × B → Y × B → Prop) (f : Ω → W) : Prop :=
  ∃ D, P.Closed r D ∧ ∀ x z, P.Agrees r D n x z → f x = f z

private theorem duplicate (P : Experiment Ω (Y × B) A I n)
    (hv : 0 < P.marginal Q v) (hy : 0 < P.marginal Q y)
    (he : ∀ x z, P.report x = v → P.report z = y → f x = g z) :
    ∑ x, P.posterior Q v x * f x = ∑ z, P.posterior Q y z * g z := by
  calc
    _ = ∑ x, ∑ z, P.posterior Q v x * P.posterior Q y z * f x := by
      simp only [← sum_mul,← mul_sum,posterior_total hy,mul_one]
    _ = ∑ z, ∑ x, P.posterior Q v x * P.posterior Q y z * g z := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
      by_cases hx : P.report x = v
      · by_cases hz : P.report z = y
        · rw [he x z hx hz]
        simp [posterior,hz]
      simp [posterior,hx]
    _ = _ := by simp only [← sum_mul,posterior_total hv,one_mul]

variable [Fintype A] {r : Y → Y → Prop} {a : Ω → W}

theorem Regular.near (h : P.Regular) (hp : P.Possible y v) (hv : 0 < P.marginal Q v)
    {y' : Y} (hy' : 0 < P.marginal Q y') (hr : ∀ b, r b b) (he : r y y')
    (ha : P.Reads (fun b c => r b.1 c.1) a) (f : W → ℝ) :
    (sample h Q y v).left (f ∘ a) = (sample h Q y' y').left (f ∘ a) := by
  obtain ⟨D,hd,ha⟩ := ha
  rw [h.left hp hv,h.left (P.possible_self _) hy']
  refine duplicate P hv hy' fun x z hx hz => ?_
  obtain ⟨w,hw⟩ := hp x hx
  rw [← hw,← hz]
  exact h.local_mean Q (x := w) (z := z) (f := f ∘ a) (fun _ => hr _) hd (fun u v e => congrArg f (ha u v e))
    (show r (P.start w).1 (P.start z).1 by
      rw [hw]
      change r y (P.report z)
      rwa [hz])

theorem Regular.far (h : P.Regular) (hp : P.Possible y v) (hv : 0 < P.marginal Q v)
    (hr : ∀ b, r b b) (he : r y v)
    (ha : P.Reads (fun b c => r b.1 c.1 ∧ b.2 = c.2) a) (f : W → ℝ) :
    (sample h Q y v).left (f ∘ a) = (sample h Q v v).left (f ∘ a) := by
  obtain ⟨D,hd,ha⟩ := ha
  rw [h.left hp hv,h.left (P.possible_self _) hv]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : P.report z = v
  · obtain ⟨w,hw⟩ := hp z hz
    refine congrArg (P.posterior Q v z * ·) ?_
    rw [← hw,← hz]
    exact h.local_mean Q (x := w) (z := z) (f := f ∘ a) (fun _ => ⟨hr _,rfl⟩) hd
      (fun u v e => congrArg f (ha u v e))
      (show r (P.start w).1 (P.start z).1 ∧ (P.start w).2 = (P.start z).2 by
        rw [hw]
        refine ⟨?_,rfl⟩
        change r y (P.report z)
        rwa [hz])
  simp [posterior,hz]

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
