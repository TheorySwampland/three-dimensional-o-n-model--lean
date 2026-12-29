module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Integral

/-! All terms of the angular estimate may be integrated at the same time centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α : ℝ}

theorem angle_weighted (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (t : ℝ) :
    Weighted α (fun u => angleRate (entropy ν) p (u,x)) t := by
  obtain ⟨C,_,hc⟩ := profile_bounds hν hp
  have hm := angle_measurable (Plane.strip hν) hp x
  have hh (u : ℝ) := abs_le.mp ((Real.norm_eq_abs _).ge.trans (hc u x hx).2)
  have hi := (weighted_linear ha C C).scale (2*p)
  exact (weighted_between ha hm hi hi (fun u => (hh u).1) (fun u => (hh u).2)).all ha hm t

theorem strip_weighted (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (t : ℝ) :
    Weighted α (pairLog (entropy ν)) t := by
  obtain ⟨C,_,hc⟩ := Bound.pair hν
  have hm : Measurable (pairLog (entropy ν)) :=
    (Probe.Straight.reading_continuous (Plane.strip hν)).measurable
  exact weighted_between ha hm (weighted_const ha 0 t) (weighted_const ha C t)
    (fun v => by rw [neg_zero]; exact (hc v).1) (fun v => (hc v).2)

theorem strip_bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t, smooth α (pairLog (entropy ν)) t ≤ D := by
  obtain ⟨D,hD,hd⟩ := Bound.pair hν
  refine ⟨D,hD,fun t => ?_⟩
  have h := smooth_mono ha (strip_weighted hν ha t) (weighted_const ha D t)
    (fun v => (hd v).2)
  simpa only [smooth,integral_mul_const,kernel_mass ha,one_mul] using h

theorem q_weighted (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (p x t : ℝ) :
    Weighted α (signal (entropy ν) (q p (exp x))) t :=
  Signal.weighted (Plane.strip hν) (Plane.reflection hν) ha (Prefix.straight hν ha t)
    (q_measurable measurable_const measurable_const measurable_id)
    (fun _ hθ => q_bound p (exp_pos x) hθ)

theorem cap_weighted (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (p x t : ℝ) :
    Weighted α (signal (entropy ν) (cap p (exp x))) t :=
  Signal.weighted (Plane.strip hν) (Plane.reflection hν) ha (Prefix.straight hν ha t)
    (cap_measurable measurable_const measurable_const measurable_id)
    (fun _ hθ => cap_bound p (exp_pos x) hθ)

theorem cap_nonneg (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (p x t : ℝ) :
    0 ≤ smooth α (signal (entropy ν) (cap p (exp x))) t :=
  smooth_nonneg ha (Profile.nonneg (Plane.strip hν) (fun _ hθ => cap_pos p (exp_pos x) hθ.1)) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
