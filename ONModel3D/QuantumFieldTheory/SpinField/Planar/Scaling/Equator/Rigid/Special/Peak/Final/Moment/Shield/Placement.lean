module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both candidate annuli have the same ratio. They fit inside a single positive ball in both fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open Stress.Fixed.Construction.Response (mesh)
open Critical.Interaction hiding radius
open Rigid.Special (primaryLaws)
open Stress.Fixed.Gap.Report (unit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ℱ O : Set (FieldLaw 2)} {m N : ℕ} {b C W A r D : ℝ} {F : Frame}
    {x c : Point 2} {f g : Point 2 → ℝ}

theorem Supply.wall (hs : Supply ν S p O b D C m N)
    (h : Field F f g x) (hF : F.ν = ν) (ht : 0 ≤ F.t) (hn : (N:ℝ) ≤ exp F.t)
    (hv : Visit ν S p O F W) (hA : 1 ≤ A) (hr : D ≤ r) (hw : 4*r*A+3 ≤ W/4)
    (hc : ∀ y, dist y c ≤ W/4 → b ≤ f y) :
    Wall F f g c A r (C/r^m) := by
  obtain ⟨t,hnear⟩ := nearest F ht c
  obtain ⟨R,d,hR,hd,ha⟩ := hs F W A r hF ht hn hv hA hr hw
  refine ⟨t,R,d,hnear,hR,hd,ha (moved (-t) (F.site f)) (fun i => Frame.site_nonneg h.smooth h.nonneg (-(-t)+i)) ?_,
    ha (moved (-t) (F.site g)) (fun i => Frame.site_nonneg h.smooth (h.nonneg.trans h.inc) (-(-t)+i)) ?_⟩
  · exact fun i hi => site_floor h.smooth h.fine h.first hc hnear hd hw hi
  exact fun i hi => site_floor h.smooth h.fine h.second (fun y hy => (hc y hy).trans (h.inc y))
    hnear hd hw hi

theorem Supply.walls (hs : Supply ν S p O b D C m N)
    (h : Field F f g x) (hF : F.ν = ν) (ht : 0 ≤ F.t) (hn : (N:ℝ) ≤ exp F.t)
    (hv : Visit ν S p O F W) (hD : 1 ≤ D) (hr : D ≤ r) (hw : W = 10000*r^2)
    (hc : (∀ y, ‖y‖ ≤ W/4 → b ≤ f y) ∨ (∀ y, dist y x ≤ W/4 → b ≤ f y)) :
    ∃ c : Point 2, (c = 0 ∨ c = x) ∧ Wall F f g c 16 r (C/r^m) ∧
      Wall F f g c (128*r) r (C/r^m) := by
  have hc' : ∃ c : Point 2, (c = 0 ∨ c = x) ∧ ∀ y, dist y c ≤ W/4 → b ≤ f y := by
    rcases hc with hc|hc
    · exact ⟨0,Or.inl rfl,fun y hy => hc y (by rwa [dist_zero_right] at hy)⟩
    exact ⟨x,Or.inr rfl,hc⟩
  obtain ⟨c,hc,hb⟩ := hc'
  have hr' := hD.trans hr
  exact ⟨c,hc,hs.wall h hF ht hn hv (by norm_num) hr (by nlinarith only [hr',hw]) hb,
    hs.wall h hF ht hn hv (by linarith only [hr']) hr (by nlinarith only [hr',hw]) hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
