module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Lift
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Linear
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Bounds
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Polynomial

/-! Testing the scalar reading multiplied by a sharp magnetic spin.
Only predictions of the scalar on the intermediate box need a moment
bound. The exterior magnetic test has bounded norm by strong convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Planar.Stress Planar.Stress.Geometry
open Uniqueness.Rank.Radial.Wall
open Planar.Recovery.Layer.Match.Sphere (unit)
open Shear.Net.Window (Atom)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system primary_dimension)
open Bond.Single.Barrier.Compact (from_strong)
open Uniqueness (Realizes)
open Dose.Leg
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_boundary)
open PhaseDiagram Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u s : ℕ → ℕ} {v : ℕ → Site} {p : Ultrafilter ℕ} {t : Spacing}
    {X : ℕ → Bond.Observable} {x : Read.space Q (dimension f Q)}
    {M : ℝ} {z : Point 2} {μ : Crossing.Spectrum}

theorem outer_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (t : Spacing) (a : Atom) :
    ∃ B : ℝ, ∀ᶠ i in p, ‖Bond.Single.vector ν
      (Read.observation ν hS f Q (dimension f Q) t a (h.pos i))‖ ≤ B := by
  have sc := (primary_dimension hν hS hf hQ).1
  have hm := (primary_system hν hS hf hQ).regular.products
  have hn := (from_strong hk (Read.polynomial hν hS hf h sc hm t a)).norm h.limit.1 hk
  exact ⟨_,(hn.eventually_lt_const (lt_add_one _)).mono fun i hi => hi.le⟩

theorem sharp (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (r : Bond.Radial Q (dimension f Q) μ) (g : Geometry r.K (dimension f Q))
    (hr : r.K = normalizedKernel Q)
    (hu : ∀ i, u i = 2*s i) (hs : Tendsto s (p : Filter ℕ) atTop)
    (hx : ∀ᶠ i in p, DependsOn (X i) (box (s i/8) : Set Site))
    (hX : ∀ᶠ i in p, Direction.moment ν 8 (Determinant.predict betaChi
      (box (s i/4-1)) (X i)) ≤ M)
    (ho : Atomic.Observed ν hS f Q (dimension f Q) h.pos p unit X x)
    (ht : 6 ≤ t.val) (hz : radius z = 1/2) (hn : ∀ i, ‖v i‖ = (s i:ℝ))
    (hv : ∀ i, position (reciprocal (u i) (h.pos i)) (v i) = z) :
    Atomic.Observed ν hS f Q (dimension f Q) h.pos p t
      (fun i => X i * Pairing.leg ν (s i) (v i) 0)
      ((Kelvin.normal (dimension f Q))⁻¹ • point (normalizedKernel Q) (dimension f Q) t hz x) := by
  have he : ν = XY.freeState betaChi := free_unique hν free_boundary
  subst ν
  let N := XY.freeState betaChi
  refine lift r g (Bond.cluster_wick hν hS hf hQ.1) hr ho (by linarith only [ht]) hz ?_
  intro w
  let Y := fun i => Read.observation N hS f Q (dimension f Q) t (Read.atom w) (h.pos i)
  have hY : ∀ᶠ i in p, DependsOn (Y i) (Bond.ball (3*s i) : Set Site)ᶜ := by
    refine .of_forall fun i =>
      (Atomic.observation_exterior N hS f Q _ t _ (h.pos i)).mono
        (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Bond.ball_mono ?_)))
    rw [Bond.width,hu i,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (s i))]
  obtain ⟨hl,hb⟩ := Transfer.bounds hs hn hx hX hY
    (outer_bound hν hS hf hQ h hk t (Read.atom w))
  exact Kelvin.approximate hν hS hf hQ h hk hu hz hv
    (fun i => Transfer.test N (X i) (Y i)) hl hb

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
