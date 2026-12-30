module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the two site estimates to a coupling. In windows
contained in the resampled box the conditional mean ignores the
starting word. In the remaining windows both words agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open Network.Eliminate.Origin.Point.Trim (clip)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

local notation "Test₀" => Stress.Fixed.Gap.Report.Test

namespace Setting

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

variable {h : Reported ν p P κ δ} {a M D : ℝ} {ξ : Word A R → Word A R → ℝ}
    (s : Setting h ℓ m r n R u t a M)

include s

theorem left_error_site (hD : 0 ≤ D) (hξ : Admissible p m r n D ξ) (hi : i ∈ box n) :
    payment ξ (fun x z => ∫ σ, loss (errorAt ν p P u t n ℓ M i x σ) ∂draw ν p P u t x z) ≤
      D * costBound R a := by
  let F (x : Word A R) (σ : Ω) := loss (errorAt ν p P u t n ℓ M i x σ)
  have hf (x) : IsBoundedObservable (F x) := by
    have ht := loss_test (s.error_measurable i x)
    exact ⟨ht.1,1,ht.2⟩
  have hs : LocalRead L (3*ℓ) i F :=
    fun _ _ _ _ hx hσ => congrArg loss (s.error_local i _ _ _ _ hx hσ)
  exact (hξ.local_cost s.state h s.homogeneous s.full s.core hi (s.window hi)
    s.capacity hf hs (fun _ _ => loss_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (s.diagonal_error hi) hD)

theorem left_prediction_site (hD : 0 ≤ D) (hξ : Admissible p m r n D ξ) (hi : i ∈ box n) :
    payment ξ (fun x z => |(∫ σ, clippedAt ν P ℓ M i x σ ∂draw ν p P u t x z) -
      fieldAt (Tier.layers h) (3*ℓ) i x|) ≤ D * (M * costBound R a) := by
  let F := clippedAt (R := R) ν P ℓ M i
  let G (x z : Word A R) :=
    |(∫ σ, F x σ ∂draw ν p P u t x z) - fieldAt (Tier.layers h) (3*ℓ) i x|
  have hf (x) : IsBoundedObservable (F x) := ⟨(s.clipped_test i x).1,M,(s.clipped_test i x).2⟩
  have hg (x) : 0 ≤ G x x := abs_nonneg _
  have hl {x y z w : Word A R} (hxy : ∀ j ∈ StatisticalMechanics.move i (box m),
      Carrier.extend x j = Carrier.extend y j)
      (hzw : z = w ∨ StatisticalMechanics.move i (box m) ⊆ box u) : G x z = G y w := by
    have hm := draw_range s.state h s.full (s.window hi) hxy hzw s.capacity hf (s.clipped_local i)
    exact congrArg abs (congrArg₂ (· - ·) hm (fieldAt_local (Tier.layers h) s.width hxy))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.diagonal_prediction hi) hD)
  by_cases hc : StatisticalMechanics.move i (box m) ⊆ box u
  · refine le_trans ?_ (hξ.left s.homogeneous hi (s.window hi) hg fun _ _ he => hl he (.inr hc))
    exact payment_mono hξ.nonneg fun x z _ =>
      (hl (x := x) (y := x) (z := z) (w := x) (fun _ _ => rfl) (.inr hc)).le
  refine le_trans ?_ (hξ.right hg)
  have he := disjoint_left.mp (misses_inner s.core hc)
  exact payment_mono hξ.nonneg fun x z hx =>
    (hl (x := x) (y := z) (z := z) (w := z) (fun j hj => hξ.outer x z hx j (he hj)) (.inl rfl)).le

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
