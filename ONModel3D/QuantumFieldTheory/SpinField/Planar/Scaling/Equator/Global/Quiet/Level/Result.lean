module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Result

/-! The absolute level of every quiet window is minus the spherical
constant of its limit law. The dilation of the physical net and the
source tables on it are the two inputs, asked for only on nets that
already have wedge kinematics and the disk and ray laws. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian StatisticalMechanics
open Loop (Weight patch)
open Loop.Time
open Physical (poleValue increment)
open Rigid.Special (primaryLaws)
open Rigid.Special.Axis.MagneticNet (Disk.source quiet_laws grid_kinematics framed)
open Selection.Speed (spacing)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open Light.Plane (nested nested_le Hilbert)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {α b c γ C : ℝ} {T : ℕ → ℝ} {η : ℝ × ℝ → ℝ}

/-- A property of all physical grids of a law that have wedge kinematics
and the disk and ray laws. -/
def OnGrid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest) (P : FieldLaw 2)
    (A : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      Ground H → Prop) : Prop :=
  ∀ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 P))
    (hn : P.toMeasure ≠ Measure.dirac (0 : Field 2))
    (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
    (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop),
    let G := Recovery.Plane.Physical.ground (a := spacing ∘ t) hν hS
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hl hn hu hW ht fun n => Real.exp_neg (t n)
    Kinematics G → DiskLaw G → Rays G → A G

/-- The planar net has a dilation fixing the vacuum. -/
def Scaled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (P : FieldLaw 2) : Prop :=
  OnGrid hν hS p P fun G => ∀ s : ℝ, 0 < s →
    PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun x => s • x)

/-- Strong source tables on the physical net of a conformal law. -/
def Sourced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (P : FieldLaw 2) (η : ℝ × ℝ → ℝ) : Prop :=
  ∀ (hP : P ∈ clusterLaws ν S p) (Δ : ℝ) (hs : Scales P Δ), Conformal (Magnetic.kernel P) Δ →
    OnGrid hν hS p P fun G => ∃ V : ℝ → ℕ → ℝ,
      Table (poleValue G.vacuum (planeNet G.net)) (increment G.vacuum (planeNet G.net)) η
        (cap hν hS hp hP hs) V

/-- Quiet windows of the critical state have the level fixed by the law. -/
theorem quiet_of_source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hr : Ready (Plane.entropy ν) α b c T C γ)
    (hw : Weight η) (hn : 0 ≤ η) (hη : tsupport η ⊆ patch)
    (hF : centres (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (potential (Plane.entropy ν) α b) c) T (width 2048) ⊆ primaryLaws ν S p)
    (hd : ∀ P ∈ primaryLaws ν S p, Scaled hν hS p P)
    (hs : ∀ P ∈ primaryLaws ν S p, Sourced hν hS hp P η) :
    Equator.Quiet (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (potential (Plane.entropy ν) α b) c) T (width 2048)
      (centres (law ν S (probeUnit ν S p) ∘ spacing)
        (Window.table (potential (Plane.entropy ν) α b) c) T (width 2048))
      (fun P => -part hν hS hp P) := by
  intro k t P q hk ht hlate hflat hl
  have hP : P ∈ centres (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (potential (Plane.entropy ν) α b) c) T (width 2048) :=
    ⟨k,t,q,hk,ht,hlate,hflat,hl⟩
  refine ⟨hP,?_⟩
  have hprim := hF hP
  obtain ⟨hQ,Δ,hsc,hc⟩ := id hprim
  have h0 := (cluster_competes hν hS hp hQ).1
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have he (n : ℕ) : ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := Real.exp_neg (t n)
  obtain ⟨ρ,_,π,X,r,U,hu,W,hW,-⟩ := framed hν hS hp P t ht hl h0
  obtain ⟨M⟩ := grid_kinematics hν hS hp r ha hl h0 hu hW ht he
  obtain ⟨hD,hR⟩ := quiet_laws hν hS ha hl h0 hu hW ht he M (hr.calm hk ht hlate hflat)
  let : TopologicalSpace.SeparableSpace (Hilbert hν (nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl h0 hu hW ht he
  have hv := (Physical.vacuum_limit hν (Disk.source hν hS ha hl h0 hu hW ht he M) hu
    (nested_le U hW) (hd P hprim t ht hl h0 U hu W hW M hD hR) hr hk ht hlate hflat hw hn hη).2
  obtain ⟨V,htab⟩ := hs P hprim hQ Δ hsc hc t ht hl h0 U hu W hW M hD hR
  exact (htab.value hw ((expansion hν hS hp hQ hsc hc).2 hw hη) hv).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
