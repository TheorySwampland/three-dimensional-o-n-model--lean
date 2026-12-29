module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Weight.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Weight.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Ratio
import Mathlib.Order.Filter.Curry

/-! The insertion estimate for a true bond uses the norm of the inner
prediction at the highest visible energy. Each smooth cut may use its
own constants. No uniformity as the cut approaches points is needed. -/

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

theorem one_sided (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q)
    (hk : (p : Filter ℕ) ≤ atTop) {L : ℝ} (hL : 0 ≤ L)
    (hB : ∀ᶠ j in atTop, ∀ᶠ i in p,
      (tick j)^d * ‖innerWall ν (clock j) (u i)‖ ≤ L) :
    OneSided ν hS f Q h.pos p d := by
  intro k a c g hg hp
  have h₁ := rest_valid c hg
  have h₂ := pair_valid c hg
  have h₁' := rest_nonneg c hp
  have h₂' := pair_nonneg c hp
  obtain ⟨J,hJ,hg₁⟩ := coverage h₁ (dimension f Q)
  obtain ⟨J',_,hg₂⟩ := coverage h₂ (dimension f Q)
  let R := max J J'
  let W := boxes u h.pos R
  let B := frame ν S f Q hh h.pos c.rest.q (rest c g) W
  let P := frame ν S f Q hh h.pos c.pair.q (pair c g) W
  have hr₁ : Represents ν hS f Q h.pos c.rest.q h₁ B :=
    frame_represents ν hS f Q hh h.pos c.rest.q h₁ fun _ =>
      Eventually.of_forall fun _ => hg₁ R (le_max_left ..) _ _
  have hr₂ : Represents ν hS f Q h.pos c.pair.q h₂ P :=
    frame_represents ν hS f Q hh h.pos c.pair.q h₂ fun _ =>
      Eventually.of_forall fun _ => hg₂ R (le_max_right ..) _ _
  have hb := frame_positive ν S f Q hh h.pos c.rest.q h₁ h₁' W
  have hp' := frame_positive ν S f Q hh h.pos c.pair.q h₂ h₂' W
  obtain ⟨C,_,hc⟩ := priced hν hS hf hw h hh c.rest.q h₁ (append_valid c hg) h₁' W
  obtain ⟨D,_,hd⟩ := uniform hν hS hf hw h hh c.rest.q h₁ h₂ (append_valid c hg)
    h₁' h₂' (hJ.trans_le (le_max_left J J'))
  let Y := fun j i => positivePart ν (B j i) (adjust ν (P j i))
  have he : ∀ᶠ j in atTop, ∀ᶠ i in p,
      (tick j)^d * |response ν (u i) (Y j i)| ≤ L*D := by
    refine Sharp.error hν hL hB (Eventually.of_forall fun j => ?_)
    filter_upwards [(hd j).filter_mono hk] with i hi
    exact ⟨outside_part ν _ _ (h.pos i) (scale ν S f Q hh) c.rest.q h₁ h₂ (W j i),hi⟩
  refine ⟨C,L*D,fun t ht => eventually_curry_iff.mpr ?_⟩
  filter_upwards [he] with j hj
  filter_upwards [hj,(hc j).filter_mono hk,(hb j).filter_mono hk,(hp' j).filter_mono hk,
    (hr₁ j).filter_mono hk,(hr₂ j).filter_mono hk] with i hi hC hB' hP' hX hY
  exact quadratic hν hS f Q h.pos d c hg (j := j) (i := i) hB' hP' hC hX hY ht hi

theorem tested (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i))
    (hZ : ∀ j, Reader ν hS f h.pos p sc (clock j) (Z j))
    (hy : Tendsto (fun j => (tick j)^d • Z j) atTop (𝓝 y)) :
    OneSided ν hS f Q h.pos p d := by
  obtain ⟨L,hL,hl⟩ := Sharp.dyadic hν hS hf h hk hρ hr hK hm hZ hy
  exact one_sided hν hS hf hw h hh hk hL.le hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
