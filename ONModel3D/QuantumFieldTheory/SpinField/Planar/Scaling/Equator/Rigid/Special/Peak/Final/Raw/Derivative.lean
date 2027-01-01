module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Derivative

/-! The ungated density in the physical chart is the actual directional
derivative of the finite two-hole moment at that point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Critical Motion
open scoped Topology

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)

variable {F : Frame} {w : Window} {s h : ℝ} {x : Point 2}

theorem raw_derivative (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hs : 0 < s) (hh : 0 < h)
    (hp : h ≤ ‖atPoint s x‖) (t u : ℝ) :
    HasDerivAt (fun r : ℝ =>
      2 * (b t s x ⬝ᵥ (fun i => F.moment w.u w.v w.a w.L
        (F.source (cut w.f) (along t s h x u r)) (along t s h x u r) i)))
      (rawMoment F w t s h x u) 0 := by
  have hl := (length_smooth t hs.le x u).continuous
  have hv := (direction_smooth t s x u hh hp).continuous
  simp only [← grouped_one,grouped,Pi.one_apply,mul_one]
  unfold rawMoment
  refine HasDerivAt.fun_sum fun z _ => ?_
  rw [rawEntry,drive,Insertion.response_eq hν hρ hA
    (cut_smooth w.f).continuous (cut_compact hf) hl hv]
  exact ((Insertion.pair_derivative hν hρ hA (cut_smooth w.f).continuous (cut_compact hf)
    hl hv w.u w.v z).const_mul (rawCoefficient w t s x (F.position z))).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
