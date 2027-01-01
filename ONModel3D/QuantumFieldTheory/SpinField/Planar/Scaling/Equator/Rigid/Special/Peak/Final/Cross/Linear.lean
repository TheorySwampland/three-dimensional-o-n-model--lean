module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Density
import Mathlib.Tactic.Ring

/-! Split a variation into the three components of the
velocity and a remainder supported outside the hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Cross

variable {F : Frame} {A : Observable} {u : ℝ}

variable {f d h : Point 2 → ℝ}

theorem Prepared.linear (p : Prepared F u A f)
    {b : Point 2} {e : Fin 3 → Point 2 → ℝ} (hd : Integrable d)
    (he : ∀ i, Integrable (e i)) (hh : Integrable h)
    (hv : ∀ x, d x = (∑ i, b i * e i x) + h x) :
    Cross.first F u A f d = (∑ i, b i * Cross.first F u A f (e i)) + Cross.first F u A f h := by
  let L := density F u A f
  have hj (i : Fin 3) (_ : i ∈ Finset.univ) :
      Integrable (fun x => b i * (e i x * L x)) :=
    (p.first (he i)).1.const_mul _
  have hi := integrable_finsetSum Finset.univ hj
  rw [(p.first hd).2,(p.first hh).2]
  simp_rw [fun i => (p.first (he i)).2,← integral_const_mul]
  rw [← integral_finsetSum _ hj,← integral_add hi (p.first hh).1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hv,add_mul,Finset.sum_mul,mul_assoc,L]

theorem Prepared.away (p : Prepared F u A f) (hh : Integrable h)
    (hz : ∀ x, h x * cut u x = 0) :
    Cross.first F u A f h = cov F f (center F u A f) (F.field h) := by
  rw [(p.first hh).2,(Density.covariance p.positive hh p.weight p.mark).value]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change h x * Cross.density F u A f x = _
  rw [density,mul_sub,← mul_assoc _ (cut u x),hz,zero_mul,sub_zero]

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
