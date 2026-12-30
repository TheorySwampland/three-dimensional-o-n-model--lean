module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction

/-! The quiet window is needed on one realization of the centre.
The disk and ray identities then hold on every grid of the same field law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian StatisticalMechanics
open Loop.Time
open Selection.Speed (spacing)
open Rigid.Special.Axis.MagneticNet (framed grid_kinematics quiet_laws)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open Equator.Quiet (centres)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {α b c γ C : ℝ} {T : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hr : Ready (Plane.entropy ν) α b c T C γ)
    (hq : Q ∈ centres (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (Loop.Time.potential (Plane.entropy ν) α b) c) T (Equator.Quiet.width 2048))

include hν hS hp hr hq

theorem centre_laws {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} (g : Grid Q G) : DiskLaw G ∧ Rays G := by
  have hQ := Equator.Quiet.centres_subset (Equator.probe_trajectory hν hS hp) hq
  obtain ⟨k, t, m, hk, ht, hlate, hflat, hl⟩ := hq
  have hn := (cluster_competes hν hS hp hQ).1
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have he (n : ℕ) : ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := Real.exp_neg (t n)
  obtain ⟨ρ, _, π, X, r, U, hu, W, hW, _⟩ := framed hν hS hp Q t ht hl hn
  obtain ⟨K⟩ := grid_kinematics hν hS hp r ha hl hn hu hW ht he
  obtain ⟨hd, hy⟩ := quiet_laws hν hS ha hl hn hu hW ht he K (hr.calm hk ht hlate hflat)
  exact (physical_grid r hν hS ha hl hn hu hW ht he).transfer g hd hy

/-- No flatness is required of the sequence used to read the physical observable. -/
theorem grid_laws {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) :
    let G := Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
    Nonempty (Kinematics G) ∧ DiskLaw G ∧ Rays G := by
  obtain ⟨ρ, _, π, X, r⟩ := Planar.Recovery.Plane.exists_realization hS hl
  exact ⟨grid_kinematics hν hS hp r ha hl hn hu hW ht he,
    centre_laws hν hS hp hr hq (physical_grid r hν hS ha hl hn hu hW ht he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
