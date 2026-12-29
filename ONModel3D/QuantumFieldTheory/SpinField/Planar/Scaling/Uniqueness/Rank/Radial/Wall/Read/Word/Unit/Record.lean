module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Highest
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The real record has a calibrated exterior limit as soon as the
neutral ground line and the remaining higher-energy cross tests are
known. The positive tests and energy bound come from the record itself. -/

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

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {h : Geometry K Δ}

open Stress.Shear.Net.Window (Atom placed radial radial_eq empty_radial)
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Planar.Recovery.Layer.Match.Sphere (Positive)
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ}
    {ρ B : ℝ} {v : Thermal.Bond.Magnetic Q} {V : space Q Δ}
    {H : Thermal.Infrared.Dipole} {s : Spacing}

open Thermal.Dose.Recovery (candidate)
open Equator.Rigid (Growth normalized_regular)
open Outer (calibratedPulse seed seed_windows seed_support)
open Thermal.Bond (Invariant invariant motion probe direction)
open Barrier.Compact (StrongOn from_strong)

open Thermal.Infrared.Correlation (tick tick_unit)
open Barrier.Compact (Retained)

variable {p : Ultrafilter ℕ}

namespace Unit

theorem record (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3) (hB : 0 < B)
    (hm : ∀ᶠ i in p, Retained ν ρ B (u i))
    (g : Geometry (normalizedKernel Q) (dimension f Q))
    (hL : ∀ V : space Q (dimension f Q),
      V ∈ Thermal.Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q) →
      ⟪V,vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0 →
      V ∈ Band (magneticExtension (normalizedKernel Q)) (dimension f Q) (candidate f Q) →
      V ∈ ℝ ∙ ground g (candidate f Q))
    (hC : ∀ d (y : space Q (dimension f Q)), candidate f Q < d → d < 3 →
      Eigen (magneticExtension (normalizedKernel Q)) (dimension f Q) d y →
      y ∈ Thermal.Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q) →
      ⟪y,vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0 →
      DipoleLaw (normalizedKernel Q) (dimension f Q) d y →
      Reached ν hS f Q h.pos p d y →
      (∃ L > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in p,
        (tick j)^d * ‖innerWall ν (clock j) (u i)‖ ≤ L) →
      Inserts d (candidate f Q) y (ground g (candidate f Q))) :
    ∃ v : Thermal.Bond.Magnetic Q,
      Calibrated g (candidate f Q) (integrableWords_of_limit h.limit) v ∧
      StrongOn hS f h.pos p (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v := by
  obtain ⟨v,V,hV,hv⟩ := Read.record hν hS hf hw h hk hρ hr hB hm
  have sc := (hw.primary hν hS hf h.cluster).2.1
  obtain ⟨Z,hZ,hR⟩ := dyadic hν hS hf hw h hk sc hB hm hV hv
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hunit := hg.unit hν hS hf h.cluster
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hunit)
  have hp := (normalized_regular hν hS hf h.cluster hunit).1.products
  have hU (j : ℕ) : Z j ∈ Thermal.Dose.Leg.Insert.neutral
      (normalizedKernel Q) (dimension f Q) ∧
      ⟪Z j,vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0 := by
    refine ⟨Read.neutral hν hS hf hw h ((hR j).test hν hS hf h hk hp hm (tick_unit j).2),?_⟩
    rw [← vectorize_constant g]
    refine tendsto_nhds_unique ((hR j).measures hν hS hf h hk hp hm (tick_unit j).2 constant)
      (tendsto_const_nhds.congr fun i => ?_)
    exact (measure_constant ν hS f Q _ (clock j) (h.pos i)).symm
  obtain ⟨he,hd,hf',hs,hfull,hb,hP⟩ := standard hν hS hf hw h
  obtain ⟨_,hl⟩ := Outer.level hν hS hf hw h g
  obtain ⟨heigen,hvac,hbase⟩ := normalize g hP hs hf' hfull hb he hr hl.nonzero hL hZ
    hV.radial hU (fun _ _ hy hn hc => terminal hν hS hf hw h hk hρ hr hB hm hR
      hy.limit g hn hc)
    (fun d y hy hn hc hl' hpair =>
      hC d y hl' ((hZ.ceiling hy).trans_lt hr) hy.eigen hn hc hpair
        (reached hν hS hf h hk hp hm hR hy.limit)
        (Sharp.dyadic hν hS hf h hk hρ hr hB hm hR hy.limit))
  have hc := Wall.conformal hν hS hf hw h.cluster
  have hpos : Planar.Recovery.Layer.Match.Sphere.Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster hc
  exact ⟨v,⟨hV.wall,hV.norm,eventual g hc hpos hV hp hh heigen hvac hbase hl hs
    hf' he (hd.trans (by norm_num)) _⟩,hv⟩

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
