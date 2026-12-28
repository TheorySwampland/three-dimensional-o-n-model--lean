module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Projection
import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit

/-! The exact exterior prediction of an annular spin test reads only the
first layer of sites outside the open lattice ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open StatisticalMechanics NonGaussian MeasureTheory Critical Critical.Interaction
open Equator.Window
open Stress.Fixed
open Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord)
open UniqueCFT.Entropy (cmi)
open scoped InnerProductSpace

variable {ν : State} {n : ℕ} {b d X : ℝ} {S : LatticeFamily} {f : RealTest}
    {Y : Ramp.Panel} {F : Bond.Test}

theorem supported (ν : State) (hS : IsRawField S) (f : RealTest) (hn : 0 < n)
    (hb : b < 1/8) (hF : Annular b F) :
    DependsOn (sample ν hS f (reciprocal n hn) F) (inner n : Set Site) := by
  intro σ τ he
  apply hF
  intro g hg
  have hs := ((lattice_scaled hS (probeUnit ν S f)) (reciprocal n hn)).2
  refine ((hs σ g).congr_fun ?_).unique (hs τ g)
  intro x
  by_cases hx : x ∈ inner n
  · rw [he x hx]
  have h₀ : radius (fun i => (reciprocal n hn).val * (x i : ℝ)) ∉ Set.Ioo (b/4) (b/2) := by
    rw [radius_sample]
    intro h
    apply hx
    apply mem_ball.mpr
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    linarith only [(div_lt_iff₀ hp).mp h.2, mul_lt_mul_of_pos_right hb hp, hp]
  rw [hg _ h₀, inner_zero_left, inner_zero_left]

theorem contained (n : ℕ) : inner n ⊆ ball (width 1 n) :=
  ball_mono (by unfold width; linarith only [Nat.cast_nonneg (α := ℝ) n])

theorem resampled {G : Bond.Observable} (hf : Gap.Report.Test G 1)
    (hs : DependsOn G (inner n : Set Site)) :
    Gap.Report.Test (resample betaChi (ball (width 1 n)) G) 1 ∧
    DependsOn (resample betaChi (ball (width 1 n)) G) (outer n : Set Site) := by
  constructor
  · refine ⟨(continuous_resample ..).measurable, fun σ => ?_⟩
    have hp := hf.mean (volumeLaw betaChi (ball (width 1 n)) (fun i => (σ i).val) σ).toMeasure
    rw [integral_volumeLaw] at hp
    exact hp
  obtain ⟨g,hg⟩ := Stiffness.Decouple.exists_observe hs
  have h := Stiffness.Window.dependsOn_resample betaChi (contained n) g
  rw [hg] at h
  exact h

theorem compare (hν : IsFreeBoundaryState betaChi ν) {G : Bond.Observable}
    (hf : Gap.Report.Test G 1) (hs : DependsOn G (inner n : Set Site)) (hd : 0 < d)
    (hc : cmi (Ramp.White.table hν X).H (Ramp.truth (inner n)) Y.read
      (Ramp.truth (outer n)) ≤ d^2/8) :
    ∃ q : Report.Gaussian.Table (Coord Y) → ℝ, Gap.Report.Test q 1 ∧
      let g := fun σ => Report.Gaussian.smooth q (Report.White.Predict.vector X Y σ)
      copyPair ν (width 1 n) G G ≤
      2 * (∫ σ, G σ * g σ ∂ν.toMeasure) - (∫ σ, g σ * g σ ∂ν.toMeasure) + d := by
  have hh : Disjoint (inner n) (outer n) := Finset.sdiff_disjoint.symm.mono_left (contained n)
  obtain ⟨q,hq,hu⟩ := projection hν hh hf hs hd hc
  obtain ⟨he,hr⟩ := resampled hf hs
  refine ⟨q,hq,?_⟩
  let H : Bond.Observable := ⟨_,continuous_resample betaChi (ball (width 1 n)) G⟩
  have hi := exterior_pair hν (ball (width 1 n)) G H (fun _ _ => resample_fill _ _ _ _ _)
  have hz : (∫ σ, G σ * H σ ∂ν.toMeasure) = ∫ σ, H σ * H σ ∂ν.toMeasure := hi
  refine le_trans ?_ (hu H he hr)
  change (∫ σ, G σ * H σ ∂ν.toMeasure) ≤ _
  linarith only [hz]

theorem sample_test (ν : State) (hS : IsRawField S) (f : RealTest) (a : Spacing)
    (hf : ‖F‖ ≤ 1) : Gap.Report.Test (sample ν hS f a F) 1 :=
  ⟨(sample ν hS f a F).continuous.measurable, fun _ =>
    (Real.norm_eq_abs _).symm.trans_le ((F.norm_coe_le_norm _).trans hf)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
