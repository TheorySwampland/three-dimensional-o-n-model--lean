module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Disk.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Disk.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
public import UniqueCFT.Conformal.Modular.Sector.Disk
import UniqueCFT.Conformal.WordVacuum

/-! Disk tests, the opening turn, and arm approximation on one physical vacuum net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian Equator.Loop.Time Set Metric
open Light.Plane (nested nested_le Hilbert)
open Recovery.Plane.Cone.Physical (translation_vacuum)
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Pulse (disk Slice)
open UniqueCFT.Geometry.Sector.Wing (turn armAlg)
open UniqueCFT.Entropy.Pulse (CompactTests planeNet OpeningRate)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable Vacuum)
open UniqueCFT.Entropy.Sweep (CircleCover)
open UniqueCFT.Modular.Sector (DiskLaw diskLaw_of_arms)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "g" => Trace.actual_grid hν hS ha hl hn hu hW ht he

def source (K : Kinematics G) : Lower.Source G t (nested U W) :=
  Recovery.Plane.Physical.source hν hS ha hl hn hu hW ht he K (grid_rigid g K)

theorem source_motion (K : Kinematics G) :
    (source hν hS ha hl hn hu hW ht he K).motion = K := rfl

local notation "H" => Hilbert hν (nested_le U hW) (ht.mono_left hu)
local notation "q" => source hν hS ha hl hn hu hW ht he

theorem disk_tests (K : Kinematics G) (r : ℝ) : Nonempty (CompactTests (G).net (disk r)) := by
  let : TopologicalSpace.SeparableSpace H := Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht he
  exact Transfer.disk_tests (q K) r

theorem opening_turn (K : Kinematics G) (r : ℝ) :
    ∃ u : Motion H, u (G).vacuum = (G).vacuum ∧
      ∀ V, IsOpen V → conjugate u ((G).net.alg V) = (G).net.alg (turn r '' V) :=
  Transfer.opening_turn (q K) (Trace.Grid.covariant g) (translation_vacuum hν hW (ht.mono_left hu)) r

theorem wing_approximable (K : Kinematics G) (r : ℝ) (f : Slice)
    {F : Profile} (hF : Fits 1 1 0 F) (i : Bool) : Approximable (armAlg (G).net r f F i) := by
  let : TopologicalSpace.SeparableSpace H := Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht he
  exact Transfer.wing_approximable (q K) r f hF i

theorem circle_cover (K : Kinematics G) (r : ℝ) : CircleCover (planeNet (G).net) r := by
  by_cases hr : 0 < r
  · exact (q K).circles r hr
  intro D hD hb c A hA
  have hsub : sphere c r ⊆ sphere (c + 1) 1 := by
    rcases (le_of_not_gt hr).lt_or_eq with hn | hr0
    · rw [sphere_eq_empty_of_neg hn]
      exact empty_subset _
    · rw [hr0, sphere_zero, singleton_subset_iff, mem_sphere, dist_eq_norm,
        sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_one]
  refine (q K).circles 1 one_pos D hD hb (c + 1) A fun x hx => ?_
  exact hA x ⟨hx.1, fun hs => hx.2 (hsub hs)⟩

theorem disk_law (K : Kinematics G)
    (hz : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), OpeningRate G r) : DiskLaw G := by
  let : TopologicalSpace.SeparableSpace H := Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht he
  have v : Vacuum (G).vacuum := UniqueCFT.Entropy.PulseWord.Algebra.vacuum (q K).unit
  exact @diskLaw_of_arms _ _ _ _ _ G _ v (q K).propagate (Trace.Grid.covariant g)
    (translation_vacuum hν hW (ht.mono_left hu))
    (circle_cover hν hS ha hl hn hu hW ht he K)
    (disk_tests hν hS ha hl hn hu hW ht he K)
    (opening_turn hν hS ha hl hn hu hW ht he K)
    (fun r f _ hF i => wing_approximable hν hS ha hl hn hu hW ht he K r f hF i) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk
end
