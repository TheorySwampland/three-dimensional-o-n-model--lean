module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WeakZero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Control

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ApproxField

/-! A bounded test with zero weak projection vanishes against
every strongly magnetic observation on the original lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
  {I : Type*} {g : Sheet h l j t I} {x : Ω → I → ℝ}
  {L B H J R : ι → Set Site} {ρ : ι → Measure Spin}
  {W : ι → Reading}

theorem WeakZero.pair (hw : WeakZero h l j W) (hS : IsRawField S)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hx : ∀ i, Integrable (X i) vacuum)
    (ha : ∀ ε > (0:ℝ), ∃ G : Field 2 →ᵇ ℝ, ∀ᶠ i in l,
      loss vacuum (X i) (fun σ => G (Window.normalized h (j i) σ)) < ε) :
    Tendsto (fun i => ∫ σ, X i σ * W i σ ∂vacuum) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨G,hg⟩ := ha _ (half_pos hε)
  filter_upwards [hg,Metric.tendsto_nhds.mp (hw G) _ (half_pos hε)] with i hi ht
  have he : Integrable (fun σ => G (Window.normalized h (j i) σ)) vacuum :=
    (G.continuous.comp ((lattice_scaled hS (probeUnit ν S p)).continuous _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hu := score_loss (hx i) he (hm i)
    (fun σ => (Real.norm_eq_abs _).trans_le (hb i σ))
  rw [one_mul] at hu
  simp_rw [mul_comm (W i _)] at hu
  rw [Real.dist_eq] at ht ⊢
  exact (abs_sub_le ..).trans_lt ((add_lt_add (hu.trans_lt hi) ht).trans_eq (add_halves ε))

theorem WeakZero.strong (hw : WeakZero h l j W) (hS : IsRawField S)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hx : ∀ i, Valid (X i)) (ha : Strong h l j t D X) :
    Tendsto (fun i => ∫ σ, X i σ * W i σ ∂vacuum) l (𝓝 0) := by
  refine hw.pair hS hm hb (fun i => (hx i).int _) fun ε hε => ?_
  obtain ⟨F,hf⟩ := ha _ hε
  exact ⟨F.test,hf.mono fun _ hi => hi.2⟩

theorem Discards.free (hS : IsRawField S) :
    Discards h l j g D (fun _ => vacuum) := by
  intro W hm hb _ hw F
  exact hw.strong hS hm hb (g.valid hS F) (g.strong F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
