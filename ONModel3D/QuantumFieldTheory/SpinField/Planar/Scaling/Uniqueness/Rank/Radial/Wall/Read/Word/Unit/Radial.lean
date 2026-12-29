module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Record

/-! On the common sphere the two magnetic legs can be read on either
side. After radial placement, an eigenvector contributes exactly its
power of the relative radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared hiding sample
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open Thermal.Bond.Single
open Stress.Multiple.Expansion.Window
open Thermal.Infrared.Correlation (Plane density density_eq Active)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

open Stress.Shear.Net.Window (Atom placed radial radial_eq empty_radial)
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Planar.Recovery.Layer.Match.Sphere (Positive)
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ}
    {ρ : ℝ} {v : Thermal.Bond.Magnetic Q} {V : space Q Δ}
    {H : Thermal.Infrared.Dipole} {s : Spacing}

namespace Unit

variable (g : Geometry (normalizedKernel Q) Δ) (hc : Stress.ConformalLaw Q Δ)
    (hp : Planar.Recovery.Layer.Match.Sphere.Positive Q Δ)
    (hv : Realization Q Δ ρ v V) (hm : Collision.HasProducts (normalizedLaw Q))
include hc hp hv

theorem radial_read (a : Atom) :
    ⟪v,pull Q (placed hm Δ 0 quarter a)⟫_ℝ =
    ⟪V,radial (normalizedKernel Q) Δ a.val⟫_ℝ :=
  (common hm a hp hc hv.inside (exterior_prediction hv.wall)).trans (hv.represents hm a)

include g

theorem empty_read (hz : ⟪V,vacuum (normalizedKernel Q) Δ⟫_ℝ = 0) :
    ⟪v,pull Q (placed hm Δ 0 quarter Read.empty)⟫_ℝ = 0 := by
  rw [radial_read hc hp hv]
  exact (congrArg (fun z => ⟪V,z⟫_ℝ) (empty_radial g.conformal)).trans hz

theorem leg_read (hV : Eigen (magneticExtension (normalizedKernel Q)) Δ e V)
    (hg : Valid (Correlation.block H)) (hs : s.val ≤ 1) (i : Fin 2) :
    ⟪v,pull Q (placed hm Δ 0 quarter (scaled Δ H hg hs i))⟫_ℝ =
    s.val^e * ⟪V,window (magneticExtension (normalizedKernel Q)) Δ ![i,i]
      (Correlation.block H)⟫_ℝ := by
  let w : Stress.Multiple.Expansion.Window.Word := ⟨2,![i,i],Correlation.block H,hg⟩
  have hw : (w.block.place Δ s 0).valid :=
    scale_valid (Table.ofWords_valid (fun _ : _root_.Unit => w) (fun _ => 1)) Δ hs ()
  have ht : UnitRadius s.val := ⟨s.property,hs⟩
  rw [radial_read hc hp hv]
  change ⟪V,radial (normalizedKernel Q) Δ (w.block.place Δ s 0)⟫_ℝ = _
  rw [radial_eq g.conformal hw]
  change ⟪V,window (magneticExtension (normalizedKernel Q)) Δ ![i,i]
    (placeTest Δ s 0 ∘ Correlation.block H)⟫_ℝ = _
  rw [placed_window g.conformal g.bounded hs _ hg,← flow_symm g.conformal g.bounded ht,
    hV _ ht,real_inner_smul_left]

include hm in
theorem overlap (hV : Eigen (magneticExtension (normalizedKernel Q)) Δ e V)
    (hz : ⟪V,vacuum (normalizedKernel Q) Δ⟫_ℝ = 0) (hQ : Collision.HasProducts Q)
    (X : Pulse) (hg : Valid (Correlation.block X.pair)) (hs : s.val ≤ 1)
    {t : Spacing} (hst : quarter.val * s.val = t.val) :
    (gain Q)^2 * ⟪v,(X.scale Δ e t).value hQ⟫_ℝ =
    t.val^(-e) * X.gain * (s.val^e * ∑ i : Fin 2,
      ⟪V,window (magneticExtension (normalizedKernel Q)) Δ ![i,i]
        (Correlation.block X.pair)⟫_ℝ) := by
  rw [← real_inner_smul_right,pair hm hQ X hg hs hst Δ e,
    real_inner_smul_right,inner_sub_right,inner_sum,real_inner_smul_right,
    empty_read g hc hp hv hm hz,mul_zero,sub_zero]
  refine congrArg (t.val^(-e) * X.gain * ·) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => leg_read g hc hp hv hm hV hg hs i

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
