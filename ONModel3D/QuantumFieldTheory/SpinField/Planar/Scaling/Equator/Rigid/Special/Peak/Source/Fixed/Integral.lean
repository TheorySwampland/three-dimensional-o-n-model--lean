module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Body
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The total comparison uses only a uniform bound for the difference
on the time interval. Measurability suffices for each inner integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open QFTInfra.Foundation (Point)

variable {t s u h K A B : ℝ} {x y : Point 2}

open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open scoped Topology

variable {F : Frame} {w : Window} {n ε b C : ℝ}
theorem time_integral {f g : ℝ → ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (hc : 0 ≤ C)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |f t - g t| ≤ C) :
    |(∫ t in (0:ℝ)..1, f t) - ∫ t in (0:ℝ)..1, g t| ≤ C := by
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  have hh : ∀ x ∈ Ioc (0:ℝ) 1, ‖f x - g x‖ ≤ C :=
    fun x hx => by rw [Real.norm_eq_abs]; exact hd x (Ioc_subset_Icc_self hx)
  have hi : IntegrableOn (fun x => f x - g x) (Ioc (0:ℝ) 1) :=
    (integrableOn_const (C := C) measure_Ioc_lt_top.ne).mono' (hf.sub hg).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc hh)
  change IntegrableOn (f-g) (Ioc (0:ℝ) 1) at hi
  by_cases h : IntegrableOn g (Ioc (0:ℝ) 1)
  · have h' : IntegrableOn f (Ioc (0:ℝ) 1) := by simpa using hi.add h
    rw [← integral_sub h' h,← Real.norm_eq_abs]
    simpa [Measure.real] using norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hh
  have h' : ¬ IntegrableOn f (Ioc (0:ℝ) 1) := fun he => h (by simpa using he.sub hi)
  rw [integral_undef h,integral_undef h',sub_self,abs_zero]
  exact hc

def value (F : Frame) (w : Window) (t s ε n h u : ℝ) (x : Point 2) :=
  Lattice.outer t s n x u * Lattice.moment F w t s ε h x u

structure Ready (F : Frame) (w : Window) : Prop where
  free : IsFreeBoundaryState betaChi F.ν
  smooth : 0 < F.ρ
  scalar : IsBoundedObservable F.A
  cutoff : 0 < w.f

theorem Ready.integral (e : Ready F w) (t : ℝ) (hs : 0 < s)
    (H : WindowBound n) (hh : h ∈ Ioc (0:ℝ) H.δ) (ε : ℝ) :
    StronglyMeasurable (fun u => ∫ x, value F w t s ε n h u x) := by
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  change Measurable (fun v : Lattice.Angles => value F w t s ε n h v.1 v.2)
  simp only [value,Lattice.moment,Finset.mul_sum]
  refine Finset.measurable_sum _ fun z _ => ?_
  have h := Lattice.measured_entry e.free e.smooth e.scalar e.cutoff hs H hh.1 hh.2 t ε z
  convert (measurable_const (a := ((exp F.t)^3)⁻¹)).mul h using 1
  funext v
  simp only [Lattice.entry,Pi.mul_apply]
  ring

theorem Ready.probe (e : Ready F w) (t : ℝ) (hs : 0 < s)
    (H : WindowBound n) (hh : h ∈ Ioc (0:ℝ) H.δ) (hb : b ∈ Ioc (0:ℝ) H.δ)
    (ε ε' : ℝ) (hc : 0 ≤ C) (he : ∀ u ∈ Icc (0:ℝ) 1,
      |(∫ x, value F w t s ε n h u x) - ∫ x, value F w t s ε' n b u x| ≤ C) :
    |Lattice.probe F w t s ε n h - Lattice.probe F w t s ε' n b| ≤ C :=
  time_integral (e.integral t hs H hh ε) (e.integral t hs H hb ε') hc he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
