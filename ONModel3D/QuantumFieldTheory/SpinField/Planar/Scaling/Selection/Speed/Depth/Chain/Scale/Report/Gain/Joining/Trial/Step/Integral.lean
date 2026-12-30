module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Admissible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Discard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the positive-part estimate between two fixed boxes, retaining the inherited factor two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

/-- Explicit error in a single transfer. The two counts are the
numbers of fine and coarse sites, respectively. -/
def expense (n' n C ε H E B : ℝ) : ℝ :=
  n * (B*E + 2*(C/B+ε)) + E +
    (n*(2*B)+H) * (n'*(2*E) + n*((C/B^2+E)+C/B^2))

namespace Stage

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ]
    [Nonempty U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] {R' R L' L M' M : ℕ}
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R} {p : Letters U} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {D B : ℝ} {i : Site}
    (s : Stage J T p F q G L' L M' M a C ε H E)
    (hξ : Admissible q (M*L^4) (2*R) (3*R+2*L) D ξ)

variable [Fintype U] [MeasurableSingletonClass U] [MeasurableSingletonClass V] {η : ℝ}

include s hξ

theorem integral (hD : 1 ≤ D) (hB : 0 < B) (hH : 0 ≤ H) (he : Large p F L' M' R' η) :
    payment ξ (fun y z => max 0 (defect q G L (3*R+2*L) y z)) ≤
      D*(2*η + expense (box (3*R'+2*L')).card (box (3*R+2*L)).card C ε H E B) := by
  have hd : 0 ≤ D := zero_le_one.trans hD
  have hm := he (2*D) (one_le_mul_of_one_le_of_one_le one_le_two hD) _ (s.retained hξ hd B)
  rw [mapped_payment] at hm
  let K := ((box (3*R+2*L)).card:ℝ)*(2*B)+H
  have hK : 0 ≤ K := by unfold K; positivity
  have ht := add_le_add hm (mul_le_mul_of_nonneg_left (s.discarded hξ hd hB) hK)
  rw [← cost_scale,← cost_add] at ht
  refine (s.reduce hξ hd hB).trans ?_
  have hs : cost J.θ T ξ (fun t x w =>
      max 0 (J.contrast L B t x w - J.adjusted p F L' L t x w)) ≤
      2*D*η + K*((box (3*R'+2*L')).card*(2*(D*E)) +
        (box (3*R+2*L)).card*(D*(C/B^2+E) + D*(C/B^2))) := by
    refine le_trans ?_ ht
    exact cost_mono hξ.nonneg fun y z hy t x w hx =>
      Joint.split_cost T ξ D (M'*L'^4) hB.le (s.draw.bound t y z (hξ.outer y z hy) x w hx)
  refine (add_le_add le_rfl hs).trans_eq ?_
  unfold K expense
  ring

omit hξ in
theorem large (hB : 0 < B) (hH : 0 ≤ H) (he : Large p F L' M' R' η) :
    Large q G L M R
      (2*η + expense (box (3*R'+2*L')).card (box (3*R+2*L)).card C ε H E B) :=
  fun _ hD _ hζ => s.integral hζ hD hB hH he

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
