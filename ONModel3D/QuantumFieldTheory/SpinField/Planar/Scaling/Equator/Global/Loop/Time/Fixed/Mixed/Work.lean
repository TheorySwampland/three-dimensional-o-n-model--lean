module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Ratio
import Mathlib.MeasureTheory.Integral.Prod

/-! Changing the order of the opening law and the physical time integral.
The work is positive on the full support of the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x b t u : ℝ}

open Potential.Power (support probability)

def bill (S : Finset Sweep.Site → ℝ) (x t u z : ℝ) :=
  ∫ s in t..u, work S (exp x*z) s

private theorem aperture (hx : exp x ≤ 1/16) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) :
    exp x*z ∈ Ioc (0:ℝ) (1/16) := time_aperture hx hz

theorem bill_pos (hν : IsFreeBoundaryState betaChi ν) (hx : exp x ≤ 1/16)
    (htu : t ≤ u) (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) :
    0 ≤ bill (entropy ν) x t u z :=
  intervalIntegral.integral_nonneg htu (fun s _ => work_pos hν (aperture hx hz) s)

private theorem work_map (hν : IsFreeBoundaryState betaChi ν) (x : ℝ) :
    Measurable (fun q : ℝ × ℝ => work (entropy ν) (exp x*q.2) q.1) :=
  (measurable_work hν).comp ((measurable_snd.const_mul _).prodMk measurable_fst)

theorem bill_measurable (hν : IsFreeBoundaryState betaChi ν) (x : ℝ)
    (htu : t ≤ u) : Measurable (bill (entropy ν) x t u) := by
  change Measurable (fun z => ∫ s in t..u, work (entropy ν) (exp x*z) s)
  simp only [intervalIntegral.integral_of_le htu]
  exact (work_map hν x).stronglyMeasurable.integral_prod_left'.measurable

private theorem joint (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (htu : t ≤ u) :
    Integrable (fun q : ℝ × ℝ => work (entropy ν) (exp x*q.2) q.1)
      ((volume.restrict (Ioc t u)).prod (Potential.Power.law p)) := by
  let _ := probability hp
  refine (integrable_prod_iff (work_map hν x).aestronglyMeasurable).mpr
    ⟨.of_forall (Solo.work_integrable hν hp hx),?_⟩
  have hm : IntegrableOn (motion (entropy ν) p x) (Ioc t u) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htu).mp
      (local_integral (Solo.work_weighted hν zero_lt_one hp hx 0) t u)
  refine hm.congr (.of_forall fun s => ?_)
  exact integral_congr_ae ((support p).mono fun z hz =>
    (Real.norm_of_nonneg (work_pos hν (aperture hx hz) s)).symm)

theorem bill_ratio (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) {c : ℝ} (hc : c ∈ Icc (1:ℝ) 2) :
    IntegrableOn (fun z => bill (entropy ν) x t u (c*z)) (Icc (1/32:ℝ) (1/16)) ∧
    (∫ z in Icc (1/32:ℝ) (1/16), bill (entropy ν) x t u (c*z)) ≤
      (∫ s in t..u, budget (entropy ν) p x s)/p := by
  let _ := probability hp.1
  have hj := joint hν hp.1 hx htu
  have hi : Integrable (bill (entropy ν) x t u) (Potential.Power.law p) := by
    change Integrable (fun z => ∫ s in t..u, work (entropy ν) (exp x*z) s) _
    simp only [intervalIntegral.integral_of_le htu]
    exact hj.integral_prod_right
  refine ⟨(ratio hp (bill_measurable hν x htu) (bill_pos hν hx htu) hi hc).1,
    (ratio hp (bill_measurable hν x htu) (bill_pos hν hx htu) hi hc).2.trans
      (div_le_div_of_nonneg_right ?_ hp.1.le)⟩
  have he : (∫ z, bill (entropy ν) x t u z ∂Potential.Power.law p) =
      ∫ s in t..u, motion (entropy ν) p x s := by
    simp only [bill,intervalIntegral.integral_of_le htu]
    exact (integral_integral_swap (f := fun s z => work (entropy ν) (exp x*z) s) hj).symm
  rw [he]
  refine intervalIntegral.integral_mono_on htu
    (local_integral (Solo.work_weighted hν zero_lt_one hp.1 hx 0) t u)
    (budget_integrable hν hp.1 hx t u) ?_
  intro s _
  exact (le_add_of_nonneg_left (retained_nonneg hν p s)).trans
    ((le_add_of_nonneg_right (profile_order hν hp.1 hx s)).trans (action_le hν hp.1 hx s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end
