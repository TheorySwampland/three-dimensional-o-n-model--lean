module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Nonnegative magnetic leg windows have nonnegative heat response.
Passing to a common family of approximating windows gives every neutral
cosine word in the angular cone of the actual bond reading. -/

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

open Expansion (Admissible)
open Equator.Rigid (Growth Measured)

theorem represents (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i)
    (q : Fin m → Bool) (hg : Valid g) (hp : ∀ i x, 0 ≤ g i x) :
    ∃ B, Replica.Supported B ∧ Represents ν hS f Q hu q hg B := by
  choose B hB hB' using fun j i =>
    table hS (scale ν S f Q hh) (reciprocal (u i) (hu i)) q
      (image (dimension f Q) (clock j) g) (image_window (dimension f Q) (clock j) hg hp)
  exact ⟨B,fun j => Eventually.of_forall (hB j),
    fun j => Eventually.of_forall fun i σ =>
      (scaled_sample ν hS f Q hh _ _ (hu i) q hg σ).trans (hB' j i σ)⟩

theorem smooth (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (f : RealTest) (hh : 0 < gain Q)
    (hu : ∀ i, 0 < u i) (q : Fin m → Bool) (hg : Valid g) (hp : ∀ i x, 0 ≤ g i x) :
    Admissible (vectorize Q (dimension f Q)) (form ν hS f Q hu)
      (vectorize Q (dimension f Q) (item q hg)) := by
  obtain ⟨_,hB,hB'⟩ := represents ν hS f Q hh hu q hg hp
  exact hB'.positive hν hB

theorem positive (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (f : RealTest) (hh : 0 < gain Q)
    (hu : ∀ i, 0 < u i) (hG : Geometry (normalizedKernel Q) (dimension f Q)) (a : Label k) :
    Admissible (vectorize Q (dimension f Q)) (form ν hS f Q hu)
      (a.read (normalizedKernel Q) (dimension f Q)) := by
  intro j ε he
  have he' := half_pos he
  obtain ⟨g,hg,hp,hg'⟩ := approximate hG.conformal a he'
  rw [← vectorize_item hG.conformal a.q hg] at hg'
  obtain ⟨A,hA,hA'⟩ := smooth hν hS f hh hu a.q hg hp j _ he'
  exact ⟨A,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hA hg').trans_eq (add_halves ε)),
    hA'.mono fun _ ha => (neg_le_neg (half_le_self he.le)).trans ha⟩

theorem word (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q) (hG : Geometry (normalizedKernel Q) (dimension f Q)) :
    ∀ k (a : Label k),
      Admissible (vectorize Q (dimension f Q)) (form ν hS f Q h.pos)
        (a.read (normalizedKernel Q) (dimension f Q)) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr (hg.unit hν hS hf h.cluster))
  exact fun _ a => positive hν hS f hh h.pos hG a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
