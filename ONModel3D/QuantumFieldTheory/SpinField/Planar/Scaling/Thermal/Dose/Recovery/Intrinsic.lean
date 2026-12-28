module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The critical mesh itself selects the signal coefficient.
Only the stationary moment tests are used here in addition
to the magnetic Ward measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Uniqueness (Realizes)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {Q : FieldLaw 2} {Δ d e : ℝ}

open Bond.Stationary (Tests Detects signal signal_limit detects_iff)
open Equator.Rigid (line normalizedKernel)
open Neutral.Dipole (Profile amplitude)
open Stress Stress.Insertion.Radial
open Crossing (Spectrum)
open Leg (Geometry Magnetic)

open Equator.Law (dimension)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Realizes ν S p u Q)
include hν hS hp h

theorem intrinsic (hs : Scales Q Δ) (hc : Conformal (Equator.Magnetic.kernel Q) Δ)
    (ht : Tests u h.pos 0) :
    ∃ d, (∃ y, Profile (normalizedKernel Q) Δ d y) ∧
      Tendsto (fun t => response u h.pos (1/4) t / response u h.pos (1/2) t)
        (𝓝[>] 0) (𝓝 ((1/2:ℝ)^d)) ∧
      ∀ k, Detects u h.pos k ↔ k = (1/2:ℝ)^d := by
  obtain ⟨μ,r,hr,_⟩ := Bond.Stationary.radial hν hS hp Current.bounded_twist h hs hc ht
  obtain ⟨hg,hf,_⟩ := Sphere.Scale.critical hν hS hp h hs hc
  rw [← hr] at hg hf
  obtain ⟨d,y,hy⟩ := Neutral.Dipole.profile r hg (Bond.cluster_wick hν hS hp h.cluster) hf
  refine ⟨d,?_,ratio_limit hν hS hp h hs r hr hg hy,?_⟩
  · rw [← hr]
    exact ⟨y,hy⟩
  intro k
  rw [detects_iff hν hS hp h (Bond.Stationary.axial_pos r) hs r hr,hy.test_iff r hg]

theorem unique (hw : Equator.Rigid.Measured ν S p) (ht : Tests u h.pos 0) :
    0 < ratio u h.pos ∧ Detects u h.pos (ratio u h.pos) ∧
    ∀ k, Detects u h.pos k → k = ratio u h.pos := by
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hp h.cluster
  obtain ⟨d,_,hl,hd⟩ := intrinsic hν hS hp h hs hc ht
  have he : ratio u h.pos = (1/2:ℝ)^d := hl.limUnder_eq
  rw [he]
  exact ⟨by positivity,(hd _).mpr rfl,fun k => (hd k).mp⟩

theorem trial_iff (hw : Equator.Rigid.Measured ν S p) :
    Bond.Stationary.Trial h hS ↔ Tests u h.pos 0 ∧
      ∃ T : Bond.Single.Template, Bond.Single.Reading h hS T (dimension p Q) (ratio u h.pos) ∧
        Bond.Single.Integer (T.annulus (dimension p Q)) ν hS p Q := by
  constructor
  · rintro ⟨ht,T,k,hr,hi,hd⟩
    rw [(unique hν hS hp h hw ht).2.2 k hd] at hr
    exact ⟨ht,T,hr,hi⟩
  rintro ⟨ht,T,hr,hi⟩
  exact ⟨ht,T,_,hr,hi,(unique hν hS hp h hw ht).2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
