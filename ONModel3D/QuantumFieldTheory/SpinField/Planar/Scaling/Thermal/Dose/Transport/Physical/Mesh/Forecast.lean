module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Checks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cluster.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A fixed magnetic grid, stress column, and invariant subspace
supply both types of wall data. The auxiliary heat system used to
read the signed sources may be obtained at a later depth than the
requested contour. The contour depth is uniform over grids. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open Critical NonGaussian MeasureTheory Filter
open Axis.Purity.Insert (Grid Column)
open Axis.Purity (frame)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Equator.Rigid (Measured)
open Thermal.Dose.Transport.Physical (fiber motion realizes physical_contour)
open Thermal.Exclusion.Delete.Exterior (System)
open Thermal.Exclusion.Delete.Exterior.Shell (Contours)
open Thermal.Exclusion.Wall.Separation (Window)
open Selection.Network.Eliminate.Origin.Cap.Traction.Window (budget budget_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    {N : ℕ → ℕ} (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))
    (K : Column g)

local notation "P₀" => fiber d.heated I hI
local notation "C₀" => frame hν hW g.tends (realizes hν g.large hW g.speed d.heated I hI)
local notation "S₀" => motion d.stage d.heated I hI

theorem system_of_charged (h : Charged g c hn hW d I hI hN K) :
    ∃ A > (0:ℝ), ∀ᶠ k in atTop, System C₀ S₀ N k A := by
  refine physical_contour c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale d I hI hN
    Current.bounded_twist (budget_pos K.templates.size.2.2.1).le ?_
  exact admissible.mono fun _ hk => contours_at g c hn hW d I hI hN K hk.1 hk.2 h

theorem checked_contours (h : Charged g c hn hW d I hI hN K)
    (hw : Measured ν g.F g.p) (hr : Uniqueness.Realizes ν g.F g.p N g.Q)
    (ha : g.a = Window.mesh hr)
    (hsep : ∀ {k B}, System C₀ S₀ N k B →
      d.Separation c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale I hI hr)
    (hf : ∃ n C, 0 < C ∧ Thermal.Dose.Transport.Flow ν n C) {m : ℕ} (hm : Admissible m) :
    Contours C₀ S₀ N (budget K.M) m ∧ Uniqueness.Checks ν g.F g.p g.Q P₀ := by
  obtain ⟨A,_,hs⟩ := system_of_charged g c hn hW d I hI hN K h
  obtain ⟨k,hk⟩ := hs.exists
  exact ⟨contours_at g c hn hW d I hI hN K hm.1 hm.2 h,
    d.checks_of_separation c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
      I hI g.probe hw hr ha hk (hsep hk) hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
