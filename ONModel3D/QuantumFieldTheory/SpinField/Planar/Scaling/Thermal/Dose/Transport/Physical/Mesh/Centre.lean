module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Centre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! Every scaling law is visited for long enough to contain a quiet window.
The disk and ray identities therefore transfer to each of its realizing grids. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh

open Equator
open Filter Set
open scoped Topology

open Critical Critical.Interaction Collision MeasureTheory NonGaussian StatisticalMechanics
open Equator.Orbit
open Equator.Loop.Time
open Selection.Speed (spacing)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem scaling_centre {α b c γ C : ℝ} {T : ℕ → ℝ}
    (hr : Ready (Plane.entropy ν) α b c T C γ)
    (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ) :
    Q ∈ Equator.Quiet.centres (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (potential (Plane.entropy ν) α b) c) T (Equator.Quiet.width 2048) := by
  let Y := law ν S (probeUnit ν S p)
  let l := atBot ⊓ comap Y (𝓝 Q)
  have : l.IsCountablyGenerated := visit_countablyGenerated hν hS hp Q
  obtain ⟨V,hV⟩ := l.exists_antitone_basis
  obtain ⟨s,hs,hY⟩ := ((probe_trajectory hν hS hp).mem Q).mp hQ
  obtain ⟨hm,hb⟩ := Equator.Quiet.tables hr.angle hr.rate.1 (D := 2048) (by norm_num) (by norm_num)
  refine centre hr.bounded hm hb (fun i => spacing ⁻¹' V i) ?_ ?_
  · intro t ht
    have hv : Tendsto (spacing ∘ t) atTop l := by
      intro A hA
      exact mem_map.mpr ((hV.eventually_subset hA).mono fun i hi => hi (ht i))
    have hlim := tendsto_comap_iff.mp (tendsto_inf.mp hv).2
    exact hlim
  · intro i a b
    obtain ⟨n,hn,hw⟩ := ((hs.eventually_ge_atTop a).and
      (fixed_window hν hS hp hs hY hd (hV.mem i) b zero_lt_one)).exists
    refine ⟨s n,hn,fun u hu => ?_⟩
    have hlen : |u - s n| ≤ b := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; exact sub_le_iff_le_add'.mpr hu.2
    change spacing u ∈ V i
    simpa only [add_sub_cancel] using (hw _ hlen).1

theorem laws (hd : Scales Q Δ) {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) :
    let G := Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
    Nonempty (Kinematics G) ∧ DiskLaw G ∧ Rays G := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨_,_,_,_,_,_,hr⟩ := Rigid.Special.Axis.MagneticNet.critical_ready hν hS hp
  have hc := scaling_centre hν hS hp hr hQ hd
  exact Peak.Wall.Width.Intrinsic.grid_laws hν hS hp hr hc ha hl hn hu hW ht he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
