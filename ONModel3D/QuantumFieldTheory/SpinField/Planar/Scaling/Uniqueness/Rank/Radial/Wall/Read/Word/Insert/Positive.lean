module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.OneSided
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A highest component of a true lattice orbit is detected by dipoles
and its trace is nonnegative at every pair of interior points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {n : ℕ}

local notation "rad" => Thermal.Bond.width

open Thermal.Infrared.Correlation (tick tick_unit)
open Thermal.Dose.Neutral.Fourier (Cut)
open Equator.Rigid (Measured normalized_regular Growth normalizedLaw)
open Barrier.Compact (Retained)

variable {p : Ultrafilter ℕ} {d ρ K C : ℝ} {hS : IsRawField S} {hu : ∀ i, 0 < u i}
    {y : space Q Δ} {sc : Scales Q Δ} {Z : ℕ → space Q Δ}

open Thermal.Dose.Neutral.Dipole (plain)
open Thermal.Dose.Neutral.Fourier (sign)
open Stress.Insertion.Radial (Good)

theorem Reached.pair {x : space Q (dimension f Q)}
    (hx : Reached ν hS f Q hu p d x)
    (hν : IsFreeBoundaryState betaChi ν) (hk : (p : Filter ℕ) ≤ atTop)
    (hh : 0 < gain Q) (hg : Geometry (normalizedKernel Q) (dimension f Q)) :
    PairPositive x := by
  intro z hz
  have hq : Thermal.Dose.Neutral.Fourier.charge ![true,false] = 0 := by
    simp [Thermal.Dose.Neutral.Fourier.charge,sign,Fin.sum_univ_two]
  let a : Label 0 := ⟨z,hz,![true,false],hq⟩
  have ha : a.read (normalizedKernel Q) (dimension f Q) = plain (normalizedKernel Q)
      (dimension f Q) z := by
    rw [Thermal.Dose.Neutral.Fourier.Label.read]
    change cosine _ _ z ![true,false] = _
    rw [Thermal.Dose.Neutral.Fourier.two hq,Fin.sum_univ_two]
    rfl
  rw [← ha]
  choose g hv hp ht using fun i : ℕ =>
    approximate hg.conformal a (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  have he : Tendsto (fun i => vectorize Q (dimension f Q) (item a.q (hv i))) atTop
      (𝓝 (a.read (normalizedKernel Q) (dimension f Q))) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_eq_norm,vectorize_item hg.conformal]
    exact (ht i).le
  exact ge_of_tendsto (tendsto_const_nhds.inner (𝕜 := ℝ) he)
    (Eventually.of_forall fun i => hx.nonneg hν hk hh a.q (hv i) (hp i))

theorem terminal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i))
    {sc : Scales Q (dimension f Q)}
    {x : space Q (dimension f Q)} {Z : ℕ → space Q (dimension f Q)}
    (hZ : ∀ j, Reader ν hS f h.pos p sc (clock j) (Z j))
    (hy : Tendsto (fun j => (tick j)^d • Z j) atTop (𝓝 x))
    (hg : Geometry (normalizedKernel Q) (dimension f Q))
    (hn : x ∈ Thermal.Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q))
    (hc : ⟪x,Thermal.Dose.Neutral.Dipole.vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0) :
    Detected x ∧ PairPositive x := by
  obtain ⟨_,hs⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hs.unit hν hS hf h.cluster
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have hp := (normalized_regular hν hS hf h.cluster hu).1.products
  have hx := reached hν hS hf h hk hp hm hZ hy
  exact ⟨hx.detect hν hk hh (tested hν hS hf hw h hh hk hρ hr hK hm hZ hy) hg hn hc,
    hx.pair hν hk hh hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
