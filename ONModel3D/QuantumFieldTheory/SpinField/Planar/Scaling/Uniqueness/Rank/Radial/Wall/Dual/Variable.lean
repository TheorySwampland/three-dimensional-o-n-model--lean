module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable.Pair

/-! The same moving source gives the interior record and all smaller
reflection bounds with the coefficient from its own norm history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b : ℝ}

open Planar.Recovery
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe Vector read)
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {Y : Thermal.Bond.Test}

open Planar.Recovery.Layer.Match.Sphere (unit Positive)
open Thermal.Bond (width radius_sample box_subset_ball)
open Barrier.Compact (StrongOn from_strong)
open Barrier.Compact.Variable (Active source)
open History.Moment (DX)
open Equator.Law (dimension)
open Equator.Rigid (Measured)

variable {r : ℕ → ℕ} {X : ℕ → Bond.Observable} {ρ K M a B : ℝ} {n m : ℕ}
    {p : Ultrafilter ℕ} {v : Magnetic Q}

theorem record
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i))
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v)
    (ho : Germ 1 v) :
    AEStronglyMeasurable[info interior] v Q.toMeasure ∧
      Dual.Bounded Q (dimension f Q) ρ M v := by
  have hc := conformal hν hS hf hw h.cluster
  have hp : Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster hc
  refine ⟨shared hν hS hf h (hw.primary hν hS hf h.cluster).2.1
    (s := unit) (exterior_prediction ho) le_rfl
    (fun _ hy => exterior_bound hν hS hf h hk hK hM ht hm ha hv (s := unit) le_rfl hy),?_⟩
  intro t ht' R hr hx y hy
  have h₁ : 0 < t.val := t.property
  exact (exterior_bound hν hS hf h hk hK hM ht hm ha hv ht' (hy.measurable (remote_out hr _))).trans
    (mul_le_mul_of_nonneg_left (box_norm hν hS hf h hp hc ht' hr hx hy)
      (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable
end
