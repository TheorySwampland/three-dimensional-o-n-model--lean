module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Definition

/-! The angular experiment uses the real centered bond and the same
heat prediction norm as in the radial construction. -/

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

def level (ν : Thermal.Bond.State) (n : ℕ) : Replica.Word → ℝ :=
  (D ν (rad 1 n))⁻¹ • Replica.reads ν (Thermal.Unit.U ν 0)

theorem experiment (hν : IsFreeBoundaryState betaChi ν) (u : ℕ → ℕ) :
    Replica.Experiment (fun _ => ν) (fun i => level ν (u i)) := by
  have ha : Thermal.Length.Return.Active ν :=
    ⟨_,⟨betaChi_pos,le_rfl⟩,free_unique hν (XY.freeState_free betaChi_pos.le)⟩
  exact ⟨Eventually.of_forall fun _ => ha,Eventually.of_forall fun _ =>
    (Replica.bond ν).smul (inv_pos.mpr (D_pos hν _)).le⟩

theorem response_table (ν : Thermal.Bond.State) (n : ℕ)
    (X : Thermal.Bond.Observable) (B : Replica.Table)
    (hX : ∀ σ, X σ = ∑ j, B.weight j * Replica.cosine (B.word j) σ) :
    response ν n X = B.read (level ν n) := by
  have he : X = ∑ j, B.weight j • Replica.cosine (B.word j) := by
    ext σ
    simpa only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] using hX σ
  rw [he]
  change functional ν n _ = _
  rw [map_sum,Replica.Table.read]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  change B.weight j * response ν n (Replica.cosine (B.word j)) = _
  rw [response_eq]
  rfl

theorem image_window (Δ : ℝ) (s : Spacing) (hg : Valid g)
    (hp : ∀ i x, 0 ≤ g i x) (i : Fin m) : Collision.Window (image Δ s g i) := by
  have h := (entry (fun _ => 0) hg).property.1 i
  have h₁ : UniqueCFT.Kelvin.Good (g i) := h
  refine ⟨placeTest_compact _ _ _ (placeTest_compact _ _ _ ((kelvin_acts Δ).good h₁).1),
    fun y => ?_⟩
  rw [image,placeTest_apply,placeTest_apply,kelvin_acts Δ _ h₁]
  exact mul_nonneg (Real.rpow_nonneg s.property.le _)
    (mul_nonneg (Real.rpow_nonneg quarter.property.le _)
      (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (hp _ _)))

def scale (ν : Thermal.Bond.State) (S : LatticeFamily) (f : RealTest)
    (Q : FieldLaw 2) (h : 0 < gain Q) (a : Spacing) : Spacing :=
  ⟨gain Q * (probeUnit ν S f a).val,mul_pos h (probeUnit ν S f a).property⟩

theorem scaled_sample (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (h : 0 < gain Q) (Δ : ℝ) (s : Spacing) (hn : 0 < n)
    (q : Fin m → Bool) (hg : Valid g) (σ : SpinConfiguration 2) :
    let a := reciprocal n hn
    sample ν hS f Q Δ s hn (item q hg) σ =
      charge q (image Δ s g) ((scale ν S f Q h a).val • S a σ) := by
  intro a
  rw [sample_item,← mul_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
