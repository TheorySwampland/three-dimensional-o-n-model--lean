module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Activity

/-! Translate one microscopic letter assignment before summing it out.
The stationary background and the extra scalar column move together,
including at parameter zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space slide displace measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {z : Site}
    {η θ : Wide} {n k l m : ℕ}

open Finset
open Acceleration.Start (Source)
variable {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Source F u r θ V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U : Site → A → Space F (r/2) r {0})

variable (W : Site → A → Space F (r/2) r {0}) (t : ℝ) (v : V)
    {c : ↥X → A} {c' : ↥Y → A}
variable {e : Register.shift z X = Y} {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
variable (h : Bare.Covariant e D E) (hv : ∀ x a, J (z+x) a v = J x a v)
    (hu : ∀ x a, U (z+x) a = U x a) (hw : ∀ x a, W (z+x) a = W x a)
    (hc : ∀ i : ↥X, ∀ j : ↥Y, j.val = z+i.val → c' j = c i)

include hv hu hw in
theorem augmented_slide (x : Site) (a : A) :
    augmented J U W t (z+x) a (t,v) = augmented J U W t x a (t,v) := by
  simp only [augmented,correct_apply,offset,hv,hu,hw]

include h hv hu hw hc

theorem Bare.Covariant.activity_slide :
    activity E S J U W t v c' = displace e (activity D S J U W t v c) :=
  h.value_slide (augment S)
    (initial_slide (augment S) (augmented J U W t) W (t,v) e
      (augmented_slide J U W t v hv hu hw) hw hc) t

theorem Bare.Covariant.activity_norm :
    ‖activity E S J U W t v c'‖ = ‖activity D S J U W t v c‖ := by
  rw [h.activity_slide S J U W t v hv hu hw hc]
  exact (Bare.moveEquiv e).norm_map _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
