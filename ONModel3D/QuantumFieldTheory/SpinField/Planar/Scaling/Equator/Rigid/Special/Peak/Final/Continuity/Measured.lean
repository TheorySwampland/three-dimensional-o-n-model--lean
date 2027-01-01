module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Parameter
import Mathlib.Tactic.Ring

/-! Joint measurability of the raw mixed moment under both
integrations. The support condition holds for every positive
depth and every ordered pair of cutoff exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical NonGaussian Stress.Fixed Motion

variable {F : Frame} {w : Window} {n h M b_x b_h : ℝ}

theorem measured_moment (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hn : 0 ≤ n)
    (hh : 0 < h) (hd : h ≤ exp (-n)) (ε : ℝ) :
    Measurable (fun v : Inputs => outer v.1.1.1 v.1.1.2 n v.2 v.1.2 *
      moment F w v.1.1.1 v.1.1.2 ε h v.2 v.1.2) := by
  simp only [moment,Finset.mul_sum]
  refine Finset.measurable_sum _ fun z _ => ?_
  simp only [entry,mul_left_comm (outer _ _ _ _ _) ((exp F.t ^ 3)⁻¹),
    ← mul_assoc (outer _ _ _ _ _)]
  exact (measured_term hν hρ hA hf hn hh hd ε z).const_mul _

theorem raw_measurable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hM : 0 ≤ M) (hx : 0 ≤ b_x)
    (hh : b_x ≤ b_h) : Measurable (Function.uncurry (raw F w M b_x b_h)) := by
  obtain ⟨hn,hd⟩ := gap_of_rate hM hx hh
  have hm := measured_moment hν hρ hA hf hn (exp_pos _) hd (exp (-M))
  change Measurable (fun p : ℝ × ℝ => raw F w M b_x b_h p.1 p.2)
  simp only [raw,probe,intervalIntegral.integral_of_le zero_le_one]
  exact ((hm.stronglyMeasurable.integral_prod_right' (ν := volume)).integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
