module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Chart
import Mathlib.Tactic.Ring

/-! On grouped words the weighted angular experiment gives the exact
redraw identity. Both the update and its measured exterior are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m R u n t ℓ r : ℕ} {M : ℝ}

namespace Chart

variable (c : Chart A L m R u n t ℓ)

def newLaw (x z : Word (Word A m) R) : ProbabilityMeasure Ω :=
  ⟨c.exterior.updated c.μ.toMeasure t (flat x) (flat z),
    c.exterior.prob c.free c.reported _ c.upper t (flat x) (flat z)⟩

def redraw (r : ℕ) (ht : t ≤ combine u m) (hM : 0 ≤ M) : Redraw (Word A m) Ω r n R M where
  post z := c.exterior.post (flat z)
  draw := c.newLaw
  localValue := c.left M
  defect := c.gap M
  offset := c.right
  tested i _ := c.left_test hM i
  measured i _ := c.gap_measurable hM i
  outside := c.right_measurable
  retain x z _ g B hg := by
    refine c.exterior.preserve c.free c.reported _ c.upper t (flat x) (flat z)
      (F := fun σ => g (c.right z σ)) ⟨hg.1,B,hg.2⟩ ?_
    intro σ τ hs
    exact congrArg g (congrArg (tilt c.W n z + ·) (fixedPart_exterior c.reported c.μ.toMeasure
      c.start ht c.room c.full (flat z) hs))

theorem exponent_eq (hM : 0 ≤ M) (ht : t ≤ combine u m) (hr : combine r m+t ≤ combine u m)
    {x z : Word (Word A m) R} (hx : agrees r x z) (σ : Ω) :
    (c.redraw r ht hM).exponent x z σ =
      base c.P c.μ.toMeasure (combine u m) t (flat x) (flat z) σ +
        (tilt c.W R x - tilt c.W R z) := by
  have hr' : r ≤ u := by
    have hu : r*Block.width m ≤ u*Block.width m := by unfold combine at hr; omega
    exact Nat.le_of_mul_le_mul_right hu (Block.width_pos _)
  change (∑ i ∈ box n, c.left M i x σ) + (∑ i ∈ box n, c.gap M i x σ) - c.right z σ = _
  rw [c.left_sum,right,base_eq c.reported c.μ.toMeasure c.start c.room c.full hr
    (flat_agrees hx) σ,tilt_eq c.W (hr'.trans c.inner) c.outer hx]
  ring

def Fits (q : Word (Word A m) R → ℝ) : Prop :=
  c.exterior.Weighted (q ∘ Recovery.Layer.Band.Tree.group A R m)
    (tilt c.W R ∘ Recovery.Layer.Band.Tree.group A R m)

theorem exact_redraw (hM : 0 ≤ M) (ht : t ≤ combine u m) (hr : combine r m+t ≤ combine u m)
    {q : Word (Word A m) R → ℝ} (hq : ∀ x, 0 < q x) (he : c.Fits q) :
    (c.redraw r ht hM).Exact q := by
  intro x z hx
  have hx' := flat_agrees hx
  have hz : 0 < (q ∘ Recovery.Layer.Band.Tree.group A R m) (flat z) := by simp [flat,hq]
  have hh := Exterior.Weighted.exact he c.reported c.μ.toMeasure c.upper t (x := flat x) hz
    (fun j hj => hx' j fun hc => hj (Critical.Cut.box_subset (by omega) hc))
  simp only [Function.comp_apply,flat,Equiv.apply_symm_apply] at hh
  simp_rw [c.exponent_eq hM ht hr hx]
  exact hh

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
