module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Denominator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Extract


/-! Recover the logarithm of the true finite denominator from one shared set of interpolation nodes. The diagonal has exactly the prescribed insertion counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open scoped Classical

variable {n i j : ℕ} {x y : Pair}

open UniqueCFT.Report (Law)
open Meet.Taylor (partition logarithm response series partition_unit series_coeff
  log_zero log_coeff)

variable {Ω : Type} [Fintype Ω] (p : Law Ω)

def path (n : ℕ) (H : Ω → Direction) (t : ℝ) (x : Ω) := curve n (H x) t

theorem linked.mean {f : Ω → Pair} (h : ∀ x, linked n (f x)) :
    linked n (Grade.mean p (fun x => (f x).1),fun t => Grade.mean p (fun x => (f x).2 t)) := by
  have he : (Grade.mean p (fun x => (f x).1),fun t => Grade.mean p (fun x => (f x).2 t)) =
      ∑ x, p.mass x • f x := by
    apply Prod.ext
    · rw [Prod.fst_sum]; rfl
    funext t
    rw [Prod.snd_sum,Finset.sum_apply]
    rfl
  rw [he]
  exact linked.sum fun x _ => (h x).smul _

variable {H : Ω → Direction} (h : ∀ x, constantCoeff (H x) = 0)
include h

theorem denominator_link (n : ℕ) :
    linked n (mean p (fun x => Shield.tilt (H x)),fun t => partition p (path n H t)) := by
  simp_rw [← partition_ray]
  exact linked.mean p (f := fun x => (Shield.tilt (H x),fun t => Shield.tilt (ray (curve n (H x) t))))
    (fun x => (curve_link (h x) n).tilt (h x) (fun _ => ray_zero _))

theorem log_link (n : ℕ) :
    linked n (logOf (mean p (fun x => Shield.tilt (H x))),
      fun t => logarithm p (path n H t)) := by
  simp_rw [← log_partition]
  exact (denominator_link p h n).log (constant_mean p (fun x => Shield.tilt_unit (h x)))
    (fun t => (coeff_zero_eq_constantCoeff_apply _).symm.trans (partition_unit _ _))

theorem log_expansion (n : ℕ) :
    coeff (n+1) (logOf (mean p (fun x => Shield.tilt (H x)))) =
      ∑ i ∈ range (n+1), Update.Power.extract ((n+1)^2) (n+1)
        (fun t => coeff i (response p (path (n+1) H t) (path (n+1) H t)) / (i+1:ℝ)) := by
  have he := (log_link p h (n+1)).coefficient
  rw [sum_range_succ'] at he
  simpa only [log_zero,log_coeff,Update.Power.extract,smul_zero,sum_const_zero,add_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
