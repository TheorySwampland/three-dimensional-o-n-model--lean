module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.WardSpecial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Basis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import Mathlib.Tactic.Linarith

/-! Recover the magnetic exponent, the single scalar scaling
and both chart laws for the very same sampled readings.
The axial coefficient is measured at the terminal times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.Foundation (Point)
open Peak.Wall (terminal)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (exists_realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Dose.Transport.Physical.Mesh (of_primary)
open Selection.Speed (spacing)
open Stress.Fixed (Observable)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {X : ℕ → Observable}
    {U : ℝ}

structure Law (g : Grid hν u t) (A : Mixed.Table u ν t X) (U : ℝ) : Prop where
  single : Mixed.Single A (Equator.Law.dimension g.p g.Q)
  turn : ∀ p, Cloud.Paired A (3-Equator.Law.dimension g.p g.Q)
    (Equator.Quiet.Sphere.turn p) (Equator.Quiet.Sphere.factor p)
  move : ∀ τ : ℝ, ∀ s > (0:ℝ), ∀ p v, Cloud.Paired A (3-Equator.Law.dimension g.p g.Q)
    (Motion.mapped τ s p v) (Motion.multiplier τ s p v)
  pair : ∀ x y, x ≠ y → A.H 2 ![none,none] ![x,y] = vacuum U (y-x)

set_option maxHeartbeats 1600000 in
theorem complete (g : Grid hν u t) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hpos : ∀ i, 0 < terminal (t i)) (hx : Mixed.Scalar u t X)
    (A : Mixed.Table u ν t X) (hU : AxialLaw u ν (terminal ∘ t) X U) :
    Law g A U := by
  have hn := (cluster_competes hν g.raw g.probe hP.1).1
  obtain ⟨Δ,hΔ,hc⟩ := hP.2
  obtain ⟨ρ,hρ,π,Y,c⟩ := exists_realization (a := g.a) (z := probeUnit ν g.F g.p) g.raw g.limit
  obtain ⟨_,W,_,hW⟩ := Selection.Network.Height.Transport.grids
  obtain ⟨d⟩ := of_primary c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale g.probe hΔ hc
  obtain ⟨K⟩ := Column.of_scales g hΔ (Interior.system hν g.raw g.probe hP.1 hΔ hc)
  have hc' : Conformal (Magnetic.kernel g.Q) K.Δ := by
    rw [← Equator.Law.dimension_eq hν g.raw g.probe hP.1 K.scales,
      Equator.Law.dimension_eq hν g.raw g.probe hP.1 hΔ]
    exact hc
  let I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends) := ⊤
  have hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)) := isClosed_univ
  have hN := (Final.terminal_size g.tends).1
  have hcharge := Radial.Forecast.charged_of_physical g c hn hW d I hI hN K hc' hpos
  obtain ⟨B,_,hB⟩ := Radial.Forecast.system_of_charged g c hn hW d I hI hN K hcharge
  obtain ⟨k,hk⟩ := hB.exists
  exact ⟨Mixed.Table.single g c hn hW d I hI A hP hx hk,
    Mixed.Balance.turn g c hn hW d I hI K hc' hpos hP hx A hk,
    fun t _ hs => Mixed.Balance.mapped g c hn hW d I hI K hc' hpos hP hx A hk t hs,
    Mixed.Balance.pair g c hn hW d I hI K hc' hpos hP hx A hk hU⟩

theorem dimension (g : Grid hν u t) (hP : g.Q ∈ primaryLaws ν g.F g.p) :
    3-Equator.Law.dimension g.p g.Q ∈ Set.Icc (2:ℝ) 3 := by
  obtain ⟨hΔ,_⟩ := Radial.primary_dimension hν g.raw g.probe hP
  have hb := Equator.Quiet.Level.prepare_dimension hν g.raw g.probe hP.1 hΔ
  constructor <;> linarith only [hb.1,hb.2]

theorem scaled {F : ℕ → Equator.Quiet.Profile.Insertion.Frame}
    (g : Grid hν u (Cloud.time F)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (he : ∀ i, (F i).ν = ν) :
    Drive.Scaled u F (3-Equator.Law.dimension g.p g.Q) := by
  obtain ⟨hΔ,_⟩ := Radial.primary_dimension hν g.raw g.probe hP
  refine Drive.scaled hν g.raw g.probe hP (by rw [sub_sub_cancel]; exact hΔ) he g.speed ?_ g.large
  refine g.limit.congr fun i => ?_
  have hh : g.a i = spacing (Cloud.time F i) := by
    apply Subtype.ext
    rw [g.scale]
    exact (Real.exp_neg _).symm
  rw [hh]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled
end
