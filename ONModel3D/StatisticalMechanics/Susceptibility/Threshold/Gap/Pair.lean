module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Primary

/-! Two records of a single primary law preserve their mutual inner
product. Read the difference on the shared sphere and polarize its norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (Magnetic Vector)
open Bond.Single.Barrier.Compact (StrongOn)
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open scoped InnerProductSpace Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {ρ τ : ℝ} {v w : Magnetic Q} {x y : Read.space Q (dimension f Q)}
    {X Y : ℕ → Vector ν}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ primaryLaws ν S f)
include hν hS hf hQ

theorem pair (hv : Read.Realization Q (dimension f Q) ρ v x)
    (hw : Read.Realization Q (dimension f Q) τ w y) :
    ⟪v,w⟫_ℝ = ⟪x,y⟫_ℝ := by
  have s := Equator.Rigid.Special.Radial.primary_system hν hS hf hQ
  have hp : Planar.Recovery.Layer.Match.Sphere.Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf hQ.1 s.covariance
  obtain ⟨z,hz,hn⟩ := Read.represent (v := v-w) s.positive s.regular s.moments
    s.covariance hp s.geometry
    ((hv.inside.sub hw.inside).congr (Lp.coeFn_sub _ _).symm)
    (((exterior_prediction hv.wall).sub (exterior_prediction hw.wall)).congr
      (Lp.coeFn_sub _ _).symm)
  have he : z = x-y := by
    apply Read.equal_of_reads s.geometry.conformal
    intro a
    rw [← hz (Read.atom a),inner_sub_left,inner_sub_left,
      hv.represents s.regular.products (Read.atom a),hw.represents s.regular.products (Read.atom a)]
  have he' := congrArg (fun r : ℝ => r^2) hn
  rw [he,norm_sub_sq_real,norm_sub_sq_real,hv.norm,hw.norm,hv.radial,hw.radial] at he'
  linarith only [he']

theorem pair_limit (h : Realizes ν S f u Q) {l : Filter ℕ} (hk : l ≤ atTop)
    (hv : Read.Realization Q (dimension f Q) ρ v x)
    (hw : Read.Realization Q (dimension f Q) τ w y)
    (hx : StrongOn hS f h.pos l X v) (hy : StrongOn hS f h.pos l Y w) :
    Tendsto (fun i => ⟪X i,Y i⟫_ℝ) l (𝓝 ⟪x,y⟫_ℝ) := by
  rw [← pair hν hS hf hQ hv hw]
  exact hx.inner h.limit.1 hk hy

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap
end
