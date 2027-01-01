module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Triple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtract the scalar vacuum before transferring the source word. Its internal average may be taken against the product of the two invariant observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}

theorem pair_scalar (h : IsScalarProbe F.A) (z : Site) : IsScalarProbe (pair F z) := by
  have h' := Gap.Infinity.shift_scalar z h
  obtain ⟨i,hi⟩ := h.supported
  obtain ⟨j,hj⟩ := h'.supported
  exact ⟨h.bounded.mul h'.bounded,⟨max i j,fun _ _ e => congrArg₂ (· * ·)
    (dependsOn_box_mono (le_max_left ..) hi e) (dependsOn_box_mono (le_max_right ..) hj e)⟩,
    fun O σ τ he => congrArg₂ (· * ·) (h.orthogonal O σ τ he) (h'.orthogonal O σ τ he)⟩

theorem pairing (hν : IsFreeBoundaryState betaChi F.ν) (h : IsScalarProbe F.A)
    (hw : IsBoundedObservable (F.weight g)) (z : Site) :
    Source.Expansion.raw F g (pair F z) - Asymmetric.vacuum F z * F.mass g =
      Gap.pairing F.ν (pair F z) (reduced F.ν (F.weight g)) := by
  have hp := pair_scalar h z
  have hh := Gap.Infinity.pairing_average hν hw hp
  have he : Source.Expansion.raw F g (pair F z) = Gap.pairing F.ν (internalAverage (F.weight g)) (pair F z) := by
    rw [← hh]
    simp only [Source.Expansion.raw,Gap.pairing,mul_comm]
  rw [he]
  simp only [Gap.pairing,reduced,Mesh.Grid.centered,Gap.Infinity.mean_average hν hw,mul_sub]
  rw [integral_sub ((hp.bounded.mul hw.internalAverage).integrable F.ν)
    ((hp.bounded.integrable F.ν).mul_const _),integral_mul_const]
  exact congrArg (· - _) (integral_congr_ae (.of_forall fun _ => mul_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
