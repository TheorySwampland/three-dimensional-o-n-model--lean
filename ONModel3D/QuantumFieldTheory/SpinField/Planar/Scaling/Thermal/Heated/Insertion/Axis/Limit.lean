module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Measured
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The normalized exterior projection of a critical bond has a limit whose
reading of a calibrated small pair is one for every shape of the pair. The
proof is the one for a fixed pair, which does not use its shape. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Uniqueness Uniqueness.Rank Uniqueness.Rank.Radial
open Uniqueness.Rank.Radial.Wall Uniqueness.Rank.Radial.Wall.Read
open Uniqueness.Rank.Radial.Wall.Read.Word Uniqueness.Rank.Radial.Wall.Read.Word.Unit
open Stress.Insertion.Radial hiding step
open Infrared hiding sample
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole (vacuum base)
open Stress.Fusion.Odd (Full)
open Bond.Single
open Infrared.Correlation (Plane density density_eq Active tick tick_unit)
open Equator.Rigid (normalizedKernel normalizedLaw line Measured Growth normalized_regular)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Dose.Recovery (candidate)
open Outer (calibratedPulse)
open Bond (direction)
open Barrier.Compact (StrongOn Retained)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}
    {p : Ultrafilter ℕ} {ρ B : ℝ}

/-- The small pairs of one shape at the radii 2^(-m), calibrated by Q. -/
def small (Q : FieldLaw 2) (g : Geometry (normalizedKernel Q) (dimension f Q))
    (H : Infrared.Dipole) (m : ℕ) : Pulse :=
  (calibratedPulse Q g (candidate f Q) H).chain (dimension f Q) (candidate f Q) m

theorem limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3) (hB : 0 < B)
    (hm : ∀ᶠ i in p, Retained ν ρ B (u i))
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    ∃ v : Bond.Magnetic Q, Germ 1 v ∧ ‖v‖ = 1 ∧
      (∀ (H : Infrared.Dipole) (b : ℝ), Active H →
        (calibratedPulse Q g (candidate f Q) H).supported b → 0 < b → b < 1/8 →
        ∀ᶠ m in atTop, ⟪v,(small Q g H m).value (integrableWords_of_limit h.limit)⟫_ℝ = 1) ∧
      StrongOn hS f h.pos p (fun i => direction ν (Bond.width 1 (u i)) 0) v := by
  obtain ⟨P,hΔ⟩ := Angular.profile hν hS hf hw h.cluster
  have hL := Angular.on_line hν hS hf hw h.cluster g
  obtain ⟨v,V,hV,hv⟩ := Read.record hν hS hf hw h hk hρ hr hB hm
  have sc := (hw.primary hν hS hf h.cluster).2.1
  obtain ⟨Z,hZ,hR⟩ := dyadic hν hS hf hw h hk sc hB hm hV hv
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hunit := hg.unit hν hS hf h.cluster
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hunit)
  have hp := (normalized_regular hν hS hf h.cluster hunit).1.products
  have hC : ∀ d (y : space Q (dimension f Q)), candidate f Q < d →
      Eigen (magneticExtension (normalizedKernel Q)) (dimension f Q) d y →
      y ∈ Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q) →
      ⟪y,vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0 →
      Reached ν hS f Q h.pos p d y →
      (∃ L > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in p,
        (tick j)^d * ‖innerWall ν (clock j) (u i)‖ ≤ L) →
      Wedge.Inserts d (candidate f Q) y (Channel.ground g (candidate f Q)) := by
    intro d y hd he hn hc hR hW
    have hSource := Angular.Response.Critical.source hν hS hf hw h hk hh g hR hW
    exact Angular.Column.measured hν hS hf hw h.cluster P hΔ g hd he hn hc
      (fun _ hs hs' a => hSource.label_zero P hΔ hs hs' a)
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
  obtain ⟨heigen,hvac,hbase⟩ := Unit.normalize g hP hs hf' hfull hb he hr hl.nonzero hL hZ
    hV.radial hU (fun _ _ hy hn hc => terminal hν hS hf hw h hk hρ hr hB hm hR
      hy.limit g hn hc)
    (fun d y hy hn hc hl' _ =>
      hC d y hl' hy.eigen hn hc (reached hν hS hf h hk hp hm hR hy.limit)
        (Sharp.dyadic hν hS hf h hk hρ hr hB hm hR hy.limit))
  have hc := Wall.conformal hν hS hf hw h.cluster
  have hpos : Planar.Recovery.Layer.Match.Sphere.Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster hc
  refine ⟨v,hV.wall,hV.norm,fun H b hH hs' hb₀ hb₁ => ?_,hv⟩
  have hg' := valid (X := calibratedPulse Q g (candidate f Q) H) hH hs' hb₀ hb₁
  filter_upwards [Pulse.mesh_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with m ht
  refine exact_pair g hc hpos hV hp hh heigen hvac _ hg' ?_ hbase (Outer.strength_pos hl hH) ht
  intro z hgood
  have hq : Dose.Neutral.Fourier.charge ![true,false] = 0 := by
    simp [Dose.Neutral.Fourier.charge,Dose.Neutral.Fourier.sign,Fin.sum_univ_two]
  have h := Wedge.Pair.response g hl.vacuum hs hf' he (lt_add_one _) (hd.trans (by norm_num))
    heigen hvac hgood hq
  rw [Dose.Neutral.Fourier.two hq,Fin.sum_univ_two] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis
