module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Result

/-! The local score, its defect and the predicted reading use the
same mother-cell window in a paired redraw. -/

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

open Block (width)
open Recovery.Layer.Band.Tree (index_iff)
open Reflect.Trial (ConeRead Past stage_full cone_large cone_size)
variable {d : ℕ} {i : Site}

open Reflect.Trial (rungAt_local loss_test)
variable {x y : Word (Word A m) R} {σ τ : Ω}

theorem local_read (hd : 64*ℓ^4 ≤ d)
    (hx : ∀ j ∈ Trace.window d i, Carrier.extend x j = Carrier.extend y j)
    (hs : ∀ w, index 0 L w ∈ Trace.window (3*ℓ+m) (width m • i) → σ w = τ w) :
    c.raw i x σ = c.raw i y τ ∧ c.correction i x σ = c.correction i y τ := by
  have hb : 3*ℓ ≤ d*width m := by have := c.room_for_cone hd; omega
  have hi : 8 ≤ ℓ := c.large
  have ht (a : ↥(box m)) : ∀ w, index 0 L w ∈ Trace.window (3*ℓ) (child m i a) → σ w = τ w :=
    fun w hw => hs w (Draw.between hw (Draw.point_window m i a) le_rfl)
  constructor
  · unfold raw
    rw [hx i (Trace.window_self _ _)]
    refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
    exact (rungAt_local c.reported ℓ (child m i a)).mono (by omega : ℓ+1+7 ≤ 3*ℓ)
      _ _ _ _ (flat_local i a hx hb) (ht a)
  · refine sum_congr rfl fun a _ => ?_
    exact (residual_local c.P c.μ.toMeasure _ _ c.start c.short (child m i a)).mono
      (by omega : ℓ+1 ≤ 3*ℓ) _ _ _ _ (flat_local i a hx hb) (ht a)

theorem local_fee (hd : 64*ℓ^4 ≤ d) (hw : Trace.window d i ⊆ box R)
    (ht : t ≤ combine u m) (hM : 0 ≤ M) (r : ℕ)
    (P : Site → Word (Word A m) R → ℝ) (hp : ∀ x y,
      (∀ j ∈ Trace.window d i, Carrier.extend x j = Carrier.extend y j) → P i x = P i y) :
    Restricted i d u (fun x z => (c.redraw r ht hM).fee P i (c.newLaw x z) x) := by
  have hf := c.local_mean hd hw (F := c.left M i) (fun x => ⟨(c.left_test hM i x).1,M,
    (c.left_test hM i x).2⟩) fun _ _ _ _ hx hs => congrArg (clip M) (c.local_read hd hx hs).1
  have hg := c.local_mean hd hw (F := fun x σ => Reflect.Trial.loss (c.gap M i x σ))
    (fun x => ⟨(loss_test (c.gap_measurable hM i x)).1,1,
      (loss_test (c.gap_measurable hM i x)).2⟩) (by
        intro x y σ τ hx hs
        have he := c.local_read hd hx hs
        rw [gap,gap,left,left,he.1,he.2])
  intro x y z a hx hz
  exact congrArg₂ (· + ·) (congrArg abs (congrArg₂ (· - ·) (hf x y z a hx hz) (hp x y hx)))
    (hg x y z a hx hz)

include c in
theorem target_local (hd : 64*ℓ^4 ≤ d) (F : LocalArray (Word A m)) (v : Site)
    {x y : Word (Word A m) (8*R)}
    (hx : ∀ j ∈ Trace.window d i, Carrier.extend x j = Carrier.extend y j) :
    target F v ℓ R i x = target F v ℓ R i y := by
  have hl : ℓ ≤ ℓ^4 := le_self_pow₀ (by have := c.large; omega) (by decide)
  unfold target
  apply congrArg (F (v+i) (3*ℓ))
  funext j
  exact hx _ (Draw.shift_window i (Critical.Cut.box_subset (by omega : 3*ℓ ≤ d) j.property))

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
