module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Reader

/-! Equal radial readings on the common sphere give equal magnetic
vectors. This identifies the whole prediction, including its sign,
at every fixed positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Bond (Observable Magnetic)
open Read (space Realization Represents back)
open Read.Word.Variable (Origin)
open Planar.Recovery.Strong.Magnetic (info)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {p : Ultrafilter ℕ} {ρ M a : ℝ}
    {v w : Magnetic Q} {x : space Q (dimension f Q)} {s : Spacing}

theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (ha : Compact.Input ν p u r X ρ M) (hx : Realization Q (dimension f Q) ρ v x)
    (hw : Origin ν hS f h.pos p s X w)
    (hy : ∀ hp : Collision.HasProducts (normalizedLaw Q),
      Represents Q (dimension f Q) (back sc s w) (a • x) hp) :
    back sc s w = a • v := by
  have hi : AEStronglyMeasurable[info interior] (back sc s w) Q.toMeasure := by
    rcases le_total s.val 1 with hs|hs
    · exact ha.inside hν hS hf h hk sc hw hs
    exact Compact.large_inside hν hS hf h hk sc ha hs hw
  have ho : AEStronglyMeasurable[info exterior] (back sc s w) Q.toMeasure :=
    restrict_measurable _ _
  have h₁ : AEStronglyMeasurable[info interior] (a • v : Magnetic Q) Q.toMeasure :=
    (hx.inside.const_smul a).congr (Lp.coeFn_smul a v).symm
  have h₂ : AEStronglyMeasurable[info exterior] (a • v : Magnetic Q) Q.toMeasure :=
    ((exterior_prediction hx.wall).const_smul a).congr (Lp.coeFn_smul a v).symm
  have sys := primary_system hν hS hf hQ
  have hp : Planar.Recovery.Layer.Match.Sphere.Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf hQ.1 sys.covariance
  obtain ⟨z,hz,hn⟩ := Read.represent (v := back sc s w - a • v) sys.positive sys.regular
    sys.moments sys.covariance hp sys.geometry
    ((hi.sub h₁).congr (Lp.coeFn_sub _ _).symm)
    ((ho.sub h₂).congr (Lp.coeFn_sub _ _).symm)
  have he : z = 0 := by
    apply Read.equal_of_reads sys.geometry.conformal
    intro b
    rw [← hz (Read.atom b),inner_sub_left,real_inner_smul_left,
      hy sys.regular.products (Read.atom b),hx.represents sys.regular.products (Read.atom b),
      real_inner_smul_left,sub_self,inner_zero_left]
  rw [he,norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
