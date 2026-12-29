module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Maximum

/-! On quiet physical nets a divergence spectrum forces every quiet
centre to be conformal. The disk and ray laws needed by the spectrum are
taken from the same quiet realization. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Orbit StatisticalMechanics
open Loop.Time
open Selection.Speed (spacing)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open Equator.Quiet (centres width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R : FieldLaw 2 → ℝ} {α b c γ C : ℝ} {T : ℕ → ℝ}

/-- The response of the law is the axial spectrum of a divergence on each
physical grid with wedge kinematics and the disk and ray laws. -/
def Diverges (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (R : FieldLaw 2 → ℝ) (Q : FieldLaw 2) : Prop :=
  ∀ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
    (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop),
    let G := Recovery.Plane.Physical.ground (a := spacing ∘ t) hν hS (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
      hl hn hu hW ht fun n => Real.exp_neg (t n)
    Kinematics G → DiskLaw G → Rays G → Transfer.HasDivergence.{0} R p Q

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hp in
theorem quiet_centres_primary (hr : Ready (Plane.entropy ν) α b c T C γ)
    (hf : ∀ Q ∈ clusterLaws ν S p, Framed hν hS p Q)
    (hc : ContinuousOn R (clusterLaws ν S p))
    (hz : ∀ Q ∈ clusterLaws ν S p, 0 ≤ R Q ∧ (R Q = 0 ↔ Q ∈ primaryLaws ν S p))
    (hd : ∀ Q ∈ clusterLaws ν S p, Diverges hν hS p R Q) :
    centres (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (Loop.Time.potential (Plane.entropy ν) α b) c) T (width 2048) ⊆
        primaryLaws ν S p := by
  have htr := (Equator.Quiet.tables hr.angle hr.rate.1 (D := 2048) (by norm_num) (by norm_num)).1
  refine Transfer.quiet_subset hν hS hp hr.bounded htr hc hz
    (fun P hP => exists_quiet_primary hν hS hp hr hf hP) fun P hP => ?_
  have hQ := Equator.Quiet.centres_subset (Equator.probe_trajectory hν hS hp) hP
  obtain ⟨k,t,m,hk,ht,hlate,hflat,hl⟩ := hP
  have hn := (cluster_competes hν hS hp hQ).1
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have he (n : ℕ) : ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := Real.exp_neg (t n)
  obtain ⟨ρ,_,π,X,r,U,hu,W,hW,D,hm,hfr⟩ := hf P hQ t ht hl hn
  obtain ⟨K⟩ := physical_kinematics r hν hS ha hl hn hu hW ht he hp hm hfr
  obtain ⟨hD,hR⟩ := quiet_laws hν hS ha hl hn hu hW ht he K (hr.calm hk ht hlate hflat)
  exact hd P hQ t ht hl hn U hu W hW K hD hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
