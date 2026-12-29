module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Variable.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Terminal

/-! The growing wall of a resampled magnetic seed has the same unit
calibration as the retained true bond. Its radial sign and highest
energy are read on the actual angular table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit

open Critical Filter
open Equator.Rigid (Measured normalizedKernel normalizedLaw normalized_regular Growth)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Thermal.Dose.Leg (Geometry)
open Thermal.Dose.Recovery (candidate)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (StrongOn)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Infrared.Correlation (tick_unit)
open Thermal.Dose.Neutral.Dipole (vacuum)
open Wall.Read.Word.Start (bounded)
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u r t : ℕ → ℕ} {Q : FieldLaw 2} {p : Ultrafilter ℕ} {ρ K M : ℝ}

theorem variable_measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3)
    (hK : 0 < K) (hM : 0 < M) (hT : Tendsto r (p : Filter ℕ) atTop)
    (hroom : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ht : ∀ i, 0 < t i) (h8 : ∀ᶠ i in p, 8 ≤ t i) (hl : ∀ᶠ i in p, t i ≤ r i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (bounded ν hS f (ht i)))
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    ∃ v : Thermal.Bond.Magnetic Q,
      Calibrated g (candidate f Q) (integrableWords_of_limit h.limit) v ∧
      StrongOn hS f h.pos p (fun i =>
        Barrier.Compact.Variable.source ν (u i) (bounded ν hS f (ht i))) v := by
  obtain ⟨v,V,hV,hv⟩ := Read.moving hν hS hf hw h hk hρ hr hK hM hT hroom ha
  have sc := (hw.primary hν hS hf h.cluster).2.1
  obtain ⟨Z,hZ,hReader⟩ := Word.Variable.dyadic hν hS hf hw h hk sc hK hM hT hroom ha hV hv
  obtain ⟨P,hΔ⟩ := Angular.profile hν hS hf hw h.cluster
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hunit := hg.unit hν hS hf h.cluster
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hunit)
  have hp := (normalized_regular hν hS hf h.cluster hunit).1.products
  have hU (j : ℕ) :=
    variable_neutral hν hS hf hw h hk hp hK hM hT hroom ht h8 hl ha (tick_unit j).2 (hReader j)
  obtain ⟨he,hd,hfloor,hs,hfull,hb,hP⟩ := standard hν hS hf hw h
  obtain ⟨_,hlevel⟩ := Outer.level hν hS hf hw h g
  have source (d : ℝ) (y : space Q (dimension f Q))
      (hy : Thermal.Infrared.Wedge.Summit (Stress.magneticExtension (normalizedKernel Q))
        (dimension f Q) V Thermal.Infrared.Correlation.tick Z d y) :=
    Angular.Response.Family.source_of_room hν hS hf hw h hk hh ht h8 hl hT hroom g
      (Word.Variable.reached hν hS hf h hk hp hK hM hT hroom ha hReader hy.limit)
      (Word.Variable.Sharp.dyadic hν hS hf h hk hρ hr hK hM hT hroom ha hReader hy.limit)
  obtain ⟨hEig,hVac,hBase⟩ := normalize g hP hs hfloor hfull hb he hr hlevel.nonzero
    (Angular.on_line hν hS hf hw h.cluster g) hZ hV.radial hU
    (fun d y hy hn hc => Angular.Response.Family.terminal (source d y hy) P hΔ hlevel.vacuum hn hc)
    (fun d y hy hn hc hl' _ => Angular.Column.measured hν hS hf hw h.cluster P hΔ g hl' hy.eigen hn hc
      (fun _ hs hs' a => (source d y hy).label_zero P hΔ hs hs' a))
  have hc := Wall.conformal hν hS hf hw h.cluster
  have hpos : Planar.Recovery.Layer.Match.Sphere.Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster hc
  exact ⟨v,⟨hV.wall,hV.norm,eventual g hc hpos hV hp hh hEig hVac hBase hlevel hs hfloor he
      (hd.trans (by norm_num)) _⟩,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit
end
