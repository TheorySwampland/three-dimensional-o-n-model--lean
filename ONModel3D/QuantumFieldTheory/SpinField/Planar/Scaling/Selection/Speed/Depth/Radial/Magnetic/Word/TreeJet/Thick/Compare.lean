module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Test

/-! Sum the deviations of two finite predictions by a single exterior sign test. The estimate counts no atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}

variable [Fintype I] (hy : ∀ i, Test (Y i) 1) (hn : ∀ i σ, 0 ≤ Y i σ)
    (ht : ∀ σ, ∑ i, Y i σ = 1) {M Z : Observable}


variable {J : Type} [Fintype J] {W : J → Observable}
    (hw : ∀ i, Test (W i) 1) (hp : ∀ i σ, 0 ≤ W i σ)
    (hu : ∀ σ, ∑ i, W i σ = 1)

include hw hp in
theorem dual (ν : ProbabilityMeasure Ω) (hg : Test G C) (hz : Test Z D)
    {a b : J → ℝ}
    (ha : ∀ i, (∫ σ, W i σ ∂ν.toMeasure) = a i)
    (hb : ∀ i, (∫ σ, W i σ * Z σ ∂ν.toMeasure) = a i * b i) (f : J → ℝ) :
    (∫ σ, (G σ - Z σ) * value W f σ ∂ν.toMeasure) =
      ∑ i, a i * (forecast ν W G i - b i) * f i := by
  have hi (i : J) : Integrable (fun σ => W i σ * G σ - W i σ * Z σ) ν.toMeasure := (((hw i).mul hg).integrable ν.toMeasure).sub
    (((hw i).mul hz).integrable ν.toMeasure)
  have he (σ : Ω) : (G σ - Z σ) * value W f σ =
      ∑ i, (W i σ * G σ - W i σ * Z σ) * f i := by
    unfold value
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (hi i).mul_const _)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_mul_const,integral_sub (((hw i).mul hg).integrable _)
    (((hw i).mul hz).integrable _),hb,← weighted ν hw hp hg i,ha,mul_sub]

include hy hn ht hw hp hu in
theorem compare {S T : Set Site} {d : ℝ} (he : Transfer.Estimate ν Y S T d)
    (hg : Test G C) (hc : 0 < C) (hs : DependsOn G S)
    (hl : ∀ f, DependsOn (value W f) Tᶜ) (hm : Test M D) (hd : 0 < D)
    {a b : J → ℝ}
    (ha : ∀ i, (∫ σ, W i σ ∂ν.toMeasure) = a i)
    (hb : ∀ i, (∫ σ, W i σ * value Y (forecast ν Y M) σ ∂ν.toMeasure) = a i * b i) :
    ∑ i, a i * |b i - forecast ν W G i| ≤ C*d + ∫ σ, |G σ - M σ| ∂ν.toMeasure := by
  let f := fun i => if b i ≤ forecast ν W G i then (1:ℝ) else -1
  have hf : ∀ i, |f i| ≤ 1 := fun i => by unfold f; split <;> simp
  have h := tested_change hy hn ht he hg hc hs (value_test hw hp hu hf) (hl f) hm hd
  rw [dual hw hp ν hg (value_test hy hn ht (forecast_bound ν hy hn hm hd)) ha hb f] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ((le_abs_self _).trans h)
  rw [abs_sub_comm]
  unfold f
  split
  · rw [abs_of_nonneg (sub_nonneg.mpr ‹_›),mul_one]
  rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ‹_›)),mul_neg,mul_neg_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
