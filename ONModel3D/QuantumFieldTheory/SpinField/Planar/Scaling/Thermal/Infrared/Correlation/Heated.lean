module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Atom

/-! A single radial cutoff works for all physical locations on the
heated row. Its positive width is obtained from the actual wall count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open Stress.Insertion
open Stress.Insertion.Radial hiding step
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (plain traceAt pairAt vacuum shift)
open Stress.Fixed.Shell.Plane (radius_sub)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ e a : ℝ} {u v : Config 2 2}

open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (Regular)
open Channel (ground)

variable {h : Dose.Leg.Geometry K Δ}

theorem Level.restrict {p : ℝ} (hl : Level h e a) (he : e < p) (hp : p ≤ a) : Level h e p :=
  { hl with gap := he, residual := fun u hu =>
      Submodule.orthogonal_le (band_mono hp) (hl.residual u hu) }

theorem heated {S : LatticeFamily} {P : FieldLaw 2}
    (hS : IsRawField S) (hP : P ∈ Reheat.family S) (ht : Scales P Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (Reheat.componentKernel P) Δ)
    (hg : Dose.Leg.Geometry (Reheat.componentKernel P) Δ) :
    let e := Channel.bottom (Reheat.componentKernel P) Δ
    ∃ a : ℝ, Level hg e a := by
  intro e
  obtain ⟨he,he'⟩ := Channel.bounds hS hP ht hl hu hc
  have hr : 1 ≤ e := le_trans (by linarith only [hl]) he
  have hr' : e < 3 := by
    have hh := he'.trans_le (min_le_right _ _)
    unfold e
    linarith only [hh]
  have hv := Pair.unitVacuum hg
  have hw := Pair.heated hS hP ht hl.le hc
  have hf := (Channel.automatic hS hP ht hl.le hc).sup
  obtain ⟨a,ha,_,ha'⟩ := Channel.isolated hS hP ht hl hu hc
  refine ⟨a,by linarith,by linarith,hv,?_,one_pos.trans_le hr,ha,
    Channel.ground_eigen hg (one_pos.trans_le hr) hf,
    Channel.nonzero hS hP ht hl hu hc hg,?_⟩
  · obtain ⟨_,_,_,hs⟩ := hP
    exact Sphere.separated hs hS ht
  intro u h₀
  have hp := Energy.cut_perp hg.conformal hg.bounded e (charge (Reheat.componentKernel P) Δ u)
  have hh := centered hg hv hw hr hr' hf h₀
  rw [charge_eq _ _ h₀.good,map_smul,hh,smul_smul,← ha'] at hp
  rw [charge_eq _ _ h₀.good]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
