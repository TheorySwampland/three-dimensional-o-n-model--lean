module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Second

/-! The signed parameter is negative for this one-sided estimate. The
two signs of the joined word survive with exactly the same coefficient. -/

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

private theorem scalar {r a b z x t u v w l : ℝ}
    (ht : 0 < t) (hl : 0 ≤ l)
    (h₀ : 0 ≤ r + 2*(-t)*u + (-t)^2*v)
    (h₁ : (1/2:ℝ)*(a+b)-C*z ≤ u) (h₂ : v ≤ w)
    (h₃ : l*|w| ≤ x) :
    0 ≤ l*r - t*((l*a+l*b)-2*C*(l*z)) + t^2*x := by
  have hp := (mul_le_mul_of_nonneg_left h₂ hl).trans
    ((mul_le_mul_of_nonneg_left (le_abs_self _) hl).trans h₃)
  have hh := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hl ht.le)
  have hu := mul_nonneg hl h₀
  linarith only [hu,hh,mul_le_mul_of_nonneg_left hp (sq_nonneg t)]

theorem quadratic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (d : ℝ)
    {a : Label (k+1)} (c : Cut a) {g : Fin (2*(k+1)+2) → RealTest}
    (hg : Valid g) {B P : Replica.Table} {j i : ℕ}
    (hb : B.Positive) (hp : P.Positive) (hc : Priced ν B P C)
    (hB : ∀ σ, sample ν hS f Q (dimension f Q) (clock j) (hu i)
        (item c.rest.q (rest_valid c hg)) σ = ∑ l, B.weight l * Replica.cosine (B.word l) σ)
    (hP : ∀ σ, sample ν hS f Q (dimension f Q) (clock j) (hu i)
        (item c.pair.q (pair_valid c hg)) σ = ∑ l, P.weight l * Replica.cosine (P.word l) σ)
    {R t : ℝ} (ht : 0 < t)
    (hr : (tick j)^d * |response ν (u i) (positivePart ν B (adjust ν P))| ≤ R) :
    let L := fun A => reading ν hS f Q hu d A (j,i)
    0 ≤ L (item c.rest.q (rest_valid c hg)) -
        t*((L (item a.q hg)+L (item c.other.q hg)) -
          2*C*L (item c.pair.q (pair_valid c hg))) + t^2*R := by
  have he := experiment hν (fun _ => u i)
  have ha : Thermal.Length.Return.Active ν := he.active.exists.choose_spec
  have hv : Replica.Angular ν (level ν (u i)) := he.source.exists.choose_spec
  have h₀ := B.evaluated (adjust ν P) ν (level ν (u i)) hb ha hv (-t)
  have h₁ := first hp hc (hv.nonneg ha)
  have h₂ := second hν (u i) hb (adjust_positive hp hc)
  rw [overlap_response ν _ _ _ _ _ hB hP,sample_cut ν hS f Q _ _ _ c hg] at h₁
  have hsum (X Y : Thermal.Bond.Observable) :
      response ν (u i) ((1/2:ℝ) • (X+Y)) =
      (1/2:ℝ) * (response ν (u i) X + response ν (u i) Y) := by
    change functional ν (u i) _ = _
    rw [map_smul,map_add]
    rfl
  rw [hsum,← response_table ν _ _ _ hP] at h₁
  rw [← response_table ν _ _ _ hB] at h₀
  simp only [reading,form,← sample_measure]
  exact scalar ht (Real.rpow_nonneg (tick_unit j).1.le _) h₀ h₁ h₂ hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
