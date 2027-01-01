module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Fixed.Addition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Elapsed.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Joint
import Mathlib.Tactic.Positivity

/-! Use the physical pressure and time delay at the
positive curvatures, with the pressure derivative on the same
work band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame)
open Seam (Priced)
open scoped Topology

namespace Fixed

variable {f g : ℝ → ℝ} {C D x y a : ℝ}

variable {F : Frame} {w : Window} {t : ℝ}

def pressure (F : Frame) (w : Window) (t : ℝ) := extend (Seam.P F w t)

theorem regular {g : ℝ → ℝ} (hg : ∀ m : ℝ, 0 < m → ∀ a : ℝ, ContinuousOn g (Icc m a)) :
    ContinuousOn g (Ioi 0) := by
  intro a ha
  exact ((hg _ (half_pos ha) (a+1)).continuousAt
    (Icc_mem_nhds (half_lt_self ha) (lt_add_one _))).continuousWithinAt

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f)
include hν hρ hA hw

theorem positive_P (t : ℝ) : ContinuousOn (Seam.P F w t) (Ioi 0) :=
  regular fun _ hm _ => continuousOn_iff_continuous_domRestrict.mpr
    (Scalar.continuous_P hν hρ hA hw continuous_const continuous_subtypeVal
      (fun a => hm.le.trans a.property.1))

theorem positive_B (t n : ℝ) : ContinuousOn (Seam.B F w n t) (Ioi 0) :=
  regular fun _ hm _ => continuousOn_iff_continuous_domRestrict.mpr
    (Elapsed.continuous_B hν hρ hA hw n continuous_const continuous_subtypeVal hm
      (fun a => a.property.1))

theorem joint (x : ℝ) :
    Joint x (pressure F w) ∧ Joint x (Scalar.slope F w) := by
  obtain ⟨hp,hq,_⟩ := Scalar.joint hν hρ hA hw x
  exact ⟨hp.congr (fun _ hu => positive _ ((exp_pos _).trans_le hu.2.1)),hq⟩

theorem smooth (x : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    Smooth x (pressure F w t) (Scalar.slope F w t) := by
  have h := Scalar.smooth hν hρ hA hw x (Ioc_subset_Icc_self ht)
  refine ⟨continuous_band (positive_P hν hρ hA hw t) x,h.right,fun a ha => ?_⟩
  have h₀ := (exp_pos _).trans ha.1
  exact (h.deriv _ ha).congr_of_eventuallyEq
    ((lt_mem_nhds h₀).mono fun _ h => positive _ h)

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
