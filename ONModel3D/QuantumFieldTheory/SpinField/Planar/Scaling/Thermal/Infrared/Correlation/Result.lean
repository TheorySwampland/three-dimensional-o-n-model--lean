module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Mass

/-! The physical dyadic test at every single heated endpoint. The
windows and total variation budget are fixed across all limits, and
the width of the admissible spectral interval is chosen on the given row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)

open Stress.Insertion.Radial (Good)
variable {u v : Plane} {r : ℝ}
open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (Regular weight_pos weight_pow)
variable {h : Dose.Leg.Geometry K Δ} {e a : ℝ} {w : Layout}

theorem Windows.geometry (hw : Windows A H) : Reheat.Geometry H A :=
  ⟨hw.inner.admissible,hw.near,hw.inner.disjoint,hw.outer.admissible,hw.far,hw.outer.disjoint⟩

theorem geometry : Reheat.Geometry interior outer := windows.geometry

variable {S : LatticeFamily} (hS : IsRawField S) (hP : P ∈ Reheat.family S)
    (ht : Scales P Δ) (hl : 1/2 < Δ) (hu : Δ ≤ 3/4)
    (hc : Conformal (Reheat.componentKernel P) Δ)

include hS hP ht hl hu hc

theorem endpoint :
    let e := Channel.bottom (Reheat.componentKernel P) Δ
    ∃ α₀ > (0:ℝ), ∀ α ∈ Set.Ioc (0:ℝ) α₀, ∀ {A H : Dipole}, Windows A H →
      Moment.Test P H A Δ e α (budget A H) := by
  intro e
  have hg := Sphere.geometry hS hP ht (by linarith) hc
  obtain ⟨a,ha⟩ := heated hS hP ht hl hu hc hg
  refine ⟨(a-e)/4,div_pos (sub_pos.mpr ha.gap) (by norm_num),?_⟩
  intro α hα A H hw
  have hp : e < e + 4*α := by linarith only [hα.1]
  have hr : e+4*α ≤ a := by linarith only [hα.2]
  exact result hS hP ht hc (ha.restrict hp hr) hα.1 hw

theorem measured :
    let e := Channel.bottom (Reheat.componentKernel P) Δ
    ∃ α > (0:ℝ), 0 < Moment.leading P interior outer Δ e ∧
      Infrared.Radial P interior outer Δ e α (Moment.leading P interior outer Δ e) 1
        (budget outer interior) := by
  obtain ⟨α,hα,hh⟩ := endpoint hS hP ht hl hu hc
  have hs := hh α ⟨hα,le_rfl⟩ windows
  exact ⟨_,hα,hs.1,Moment.radial_iff.mp hs.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
